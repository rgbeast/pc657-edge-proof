"""Require type errors for two deliberately changed copies of the registered problem."""
from pathlib import Path
import tempfile, subprocess
s = Path('StatementCheck.lean').read_text()
for name, old, new in [('changed exponential', 'Real.exp (-c *', 'Real.exp (c *'),
                       ('changed distance', '(hne.image _)','(hne.image _) + 1')]:
    assert s.count(old) == 1
    with tempfile.TemporaryDirectory() as d:
        src = Path(d)/'Control.lean'
        src.write_text(s.replace(old,new))
        result = subprocess.run(['lean','-j1',str(src)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        msg = result.stdout
        if result.returncode != 1 or 'type mismatch' not in msg.lower() or 'fiveColorStrongSpatialMixing' not in msg:
            raise SystemExit('Unexpected result for '+name+'\n'+msg)
        print('Rejected by type checking ('+name+')')
