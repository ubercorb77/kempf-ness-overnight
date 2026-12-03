import sys, numpy as np
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from scale_sym import run
for n in (8, 16, 32, 64, 128):
    res = [run(n, s, sym=False, iters_max=40000) for s in range(8)]
    its = [r[0] for r in res]
    print(f"n={n}: iters {its}; median {np.median([i for i in its if i is not None]) if any(i is not None for i in its) else 'nan'}; reached {sum(i is not None for i in its)}/8", flush=True)
