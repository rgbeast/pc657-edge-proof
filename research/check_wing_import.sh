#!/usr/bin/env bash
# Smoke test with the four surviving rows for z = 279569 and mask 28.
set -euo pipefail
cd "$(dirname "$0")/.."
source ./lean_env.sh
mkdir -p .lake/trial-wing
export LEAN_PATH="$PWD/.lake/trial-wing:$PWD/.lake/pc657:$LEAN_PATH"
PYTHONPATH=.:research python3 -u - <<'PY'
from wing_blocks import *
h,z=3,279569
src=subprocess.check_output(['python3','research/generate_wing.py',str(h),str(z)],text=True)
parts=split(h,z,src,2907)
print([(p,n) for p,n,_ in parts])
name,n,code=parts[1]
assert n==4
out=Path('.lake/trial-wing')
token=fingerprint()
build(out,name,code,token,False)
build(out,name,code,token,True)
root=parts[-1][2]
header=root.split('theorem ',1)[0].replace('public import '+parts[0][0]+'\n','')
proof=''.join(line+'\n' for line in root.splitlines() if line.startswith('theorem m279569_28_'))+'theorem r279569_28'+root.split('theorem r279569_28',1)[1].split('theorem slab')[0]
text=header+proof+'end PC000657.Edge.Wing.Run3\n#print axioms PC000657.Edge.Wing.Run3.r279569_28\n'
build(out,'TrialWing',text,token,False)
PY
