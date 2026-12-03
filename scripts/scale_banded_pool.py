import sys, json, time
from multiprocessing import Pool
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from scale_banded import run
JOBS = [(n, s) for n in (100, 200, 400, 800) for s in range(4)] + [(1600, s) for s in range(2)]
def work(js):
    n, s = js; it, sec, err = run(n, s, iters_max=30000)
    return dict(n=n, seed=s, iters=it, sec=round(sec, 1), err=float(err))
if __name__ == "__main__":
    with Pool(8) as pool, open(sys.argv[1], "a") as f:
        for res in pool.imap_unordered(work, sorted(JOBS, key=lambda j: -j[0])):
            f.write(json.dumps(res) + "\n"); f.flush()
