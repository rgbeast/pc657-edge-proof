#!/usr/bin/env bash
# Run after check_edge_lean.sh. Mutate only temporary copies of the witness.
set -euo pipefail
cd "$(dirname "$0")"
source ./lean_env.sh
export LEAN_PATH=".lake/pc657:$LEAN_PATH"
python3 generate_book.py --check
python3 - <<'PY'
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run, PIPE, STDOUT

src = Path('EdgeBook.lean').read_text()
with TemporaryDirectory(dir='.lake') as tmp:
    path = Path(tmp) / 'Mutation.lean'
    for name, old, new, theorem in [
        ('wrong key', '⟨3,0,1,1,1,2,1⟩', '⟨3,0,1,1,1,2,2⟩', 'book_keys'),
        ('interval gap', '⟨250,500,', '⟨251,500,', 'book_valid'),
        ('zero M', '⟨0,250,1667,', '⟨0,250,0,', 'book_valid'),
    ]:
        if old not in src:
            raise ValueError(name)
        path.write_text(src.replace(old,new,1))
        result = run(['lean','-j2',str(path)],text=True,stdout=PIPE,stderr=STDOUT)
        line = src[:src.index('theorem '+theorem)].count('\n')+1
        errors = [s for s in result.stdout.splitlines() if 'error:' in s]
        if result.returncode != 1 or len(errors) != 1 or f':{line}:' not in errors[0]:
            raise RuntimeError(result.stdout[:1000])
        print(f'{name} rejected by {theorem}')
PY
lean -j"${LEAN_JOBS:-2}" -DwarningAsError=true EdgeExamples.lean
