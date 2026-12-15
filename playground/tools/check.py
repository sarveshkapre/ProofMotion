"""Run from an isolated local working copy with Python 3 and Node.js."""
from pathlib import Path
import json, os, re, subprocess, sys
from html.parser import HTMLParser
from tempfile import TemporaryDirectory

ROOT=Path(__file__).resolve().parents[1]
os.chdir(ROOT)
if not __debug__:
    raise SystemExit("Do not disable assertions")
def run(*args,**kwargs):
    subprocess.run(args,check=True,**kwargs)

class Offline(HTMLParser):
    def __init__(self):
        super().__init__()
        self.ids=set()
        self.refs=set()
        self.scripts=0
        self.policies=[]
    def handle_starttag(self,tag,attrs):
        d=dict(attrs)
        if 'id' in d:
            assert d['id'] not in self.ids, d['id']
            self.ids.add(d['id'])
        if tag=='script': self.scripts+=1
        if tag=='meta' and d.get('http-equiv')=='Content-Security-Policy':
            self.policies.append(d['content'])
        assert tag not in ('iframe','embed','object','base','form','video','audio')
        for a in ('src','href','srcset','poster','action'):
            if a in d:
                assert d[a].startswith(('#','data:')), d
                if d[a].startswith('#'): self.refs.add(d[a][1:])
        for k in ('for','aria-labelledby','aria-controls','aria-describedby'):
            if k in d:self.refs.update(d[k].split())

with TemporaryDirectory(dir=ROOT,prefix='.check-') as t:
    output=Path(t)/'index.html'
    run(sys.executable,'-IB','tools/build.py',str(output))
    assert output.read_bytes()==(ROOT/'public/index.html').read_bytes(), 'Rebuild public/index.html'
    text=output.read_text()
    p=Offline()
    p.feed(text)
    assert not p.refs-p.ids,(p.refs-p.ids)
    assert p.scripts==1 and len(p.policies)==1
    assert "default-src 'none'" in p.policies[0] and "connect-src 'none'" in p.policies[0]
    script=text.split('<script>')[1].split('</script>')[0]
    js=Path(t)/'bundle.js'
    js.write_text(script)
    run('node','--check',str(js))
    assert not re.search(r'\b(fetch|WebSocket|importScripts|eval|XMLHttpRequest|EventSource|sendBeacon|localStorage|sessionStorage)\b',script)
    assert '/*STYLE*/' not in text and '/*SCRIPT*/' not in text and 'import ' not in script
    assert not re.search(r'url\s*\(|@import',text.split('<style>')[1].split('</style>')[0])
    assert ('/User'+'s/') not in text and '127.0.0.1' not in text
    embedded=json.loads(script.split('const REFERENCE=',1)[1].split(';',1)[0])
    assert embedded==json.loads((ROOT/'evidence/catalog.json').read_text())
    print("Standalone HTML rebuilt identically. Static IDs, script syntax, offline policy and embedded data passed.")
run(sys.executable,'-IB','tests/reference.py')
suites=['tests/model.test.mjs']
if os.environ.get('PM_ROOT'):suites.append('tests/engine.test.mjs')
else:print('Optional engine round trip disabled. Set PM_ROOT to include it.')
run('node','--test',*suites)

