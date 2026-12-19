"""Audit the split of all 90 generated wing proofs without running Lean."""
import subprocess
import sys
from wing_blocks import split, wings, masks
from wing_work import frequencies

for h in (2,3):
    count, rows, peak = 0, 0, 0
    freq = frequencies(h)
    for z in wings:
        code = subprocess.check_output(
            [sys.executable,'research/generate_wing.py',str(h),str(z)], text=True)
        parts = split(h,z,code)
        subtotal = sum(k for _,k,_ in parts)
        assert subtotal == sum(freq[z,b] for b in masks)
        assert parts[-1][0] == f'EdgeWing{h}Z{z}'
        assert all(f'public import {p}\n' in parts[-1][2] for p,_,_ in parts[:-1])
        count += len(parts)-1
        peak = max(peak,max(k for _,k,_ in parts))
        rows += subtotal
    assert peak <= 1800
    assert rows == {2:89515,3:177630}[h]
    print(h,'parts',count,'rows',rows,'max',peak,flush=True)
