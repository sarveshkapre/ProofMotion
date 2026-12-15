"""Offline, zero-package build. Only checked-in project sources are bundled."""
from pathlib import Path
import argparse,json,re

root=Path(__file__).resolve().parents[1]
src=root/'src'
def inside(p):
    return p.read_text(encoding="utf-8")
def module(filename):
    s=inside(src/filename)
    s=re.sub(r'^import [^;]+;\s*','',s,flags=re.M)
    return re.sub(r'^export ','',s,flags=re.M)
def build(output):
    data=json.loads(inside(root/'evidence/catalog.json'))
    if len(data["guides"])!=201 or any(not fields[2] for item in data['guides'] for fields in item[3]):
        raise ValueError("uncertified guides")
    if len(data['targets'])!=101 or data['graze']['status']!='bracket':
        raise ValueError("incomplete observation grid")
    js='''"use strict";
(()=>{
const REFERENCE='''+json.dumps(data,separators=(',',':')).replace("<","\\u003c")+';\n'
    js+='\n'.join(module(f) for f in ('physics.mjs','optics.mjs','stage.mjs','ui.mjs'))
    js+='\n})();'
    assert '</script' not in js.lower()
    page=inside(src/'page.html').replace('/*STYLE*/',inside(src/'style.css')).replace('/*SCRIPT*/',js)
    output.parent.mkdir(exist_ok=True,parents=True)
    output.write_text(page,encoding="utf-8")
    print(output.name,len(page.encode()),'bytes')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('output',type=Path,nargs='?',default=root/'public/index.html')
    build(p.parse_args().output)

