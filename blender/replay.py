"""Check JSON exported from ProofMotion. Exit 1 if a span does not pass."""
from pathlib import Path
import argparse
import json
import sys
import tempfile
import subprocess
from fractions import Fraction

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
import pm

def check(path, out=None):
    if path.stat().st_size>pm.MAX_BYTES:
        raise ValueError("File too large")
    requests=json.loads(path.read_text())
    if not isinstance(requests,list) or len(requests) not in range(3,301,3):
        raise ValueError("Expected 1 to 100 sets of three channel requests")
    lines=['import ProofMotion']
    receipts=[]
    for i,r in enumerate(requests):
        if r['op']!='curve' or not r['controls']:
            raise ValueError("Expected curve with stored controls")
        receipt=pm.receipt(r)
        receipts.append(receipt)
        term=pm.theorem_file(receipt).replace('ProofMotion.Receipt',f'ProofMotion.Flight{i}')
        lines.extend(s for s in term.splitlines() if not s.startswith('import '))
    build=ROOT/"build"
    build.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=build) as tmp:
        source=Path(tmp)/"Flights.lean"
        source.write_text('\n'.join(lines)+'\n')
        proc=subprocess.run(['lake','env','lean','-s','65536',str(source)],cwd=ROOT,
                            text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        logs=proc.stdout.splitlines()
        if (proc.returncode or len(logs)!=len(requests)*2 or
            not all(pm.audit_messages('\n'.join(logs[2*i:2*i+2]),f'ProofMotion.Flight{i}')
                    for i in range(len(requests)))):
            raise RuntimeError("Kernel replay failed\n"+proc.stdout[-1400:])
        if out:
            out.mkdir(parents=True,exist_ok=True)
            (out/"Flights.lean").write_bytes(source.read_bytes())
            (out/"receipts.json").write_text(json.dumps(receipts,indent=2)+'\n')
            (out/"axioms.txt").write_text(proc.stdout)
    failed=[]
    for i,cert in enumerate(receipts):
        if cert['answer']['status']!='certified':
            failed.append((i//3+1,'XYZ'[i%3],cert['answer']['status']))
    cap=max(Fraction(c['answer']['bound']) for c in receipts)
    print(f"Lean replayed {len(receipts)} channels. Worst bound {float(cap):.8g} metres per axis.")
    for obj,axis,status in failed:
        print(f"Flight {obj} {axis} {status}")
    return int(bool(failed))

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('export',type=Path)
    cli.add_argument('--out',type=Path)
    args=cli.parse_args()
    sys.exit(check(args.export,args.out))
