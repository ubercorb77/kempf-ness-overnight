# G44: independent n = 6 monodromy run (different start pair), save solutions, then trace test for completeness
using HomotopyContinuation, LinearAlgebra, Random, Serialization
src = read("scripts/op1_hc.jl", String)
src = replace(src, "Random.seed!(n)" => "Random.seed!(1000 + n)")
src = replace(src, r"t0 = time\(\).*"s => "")
include_string(Main, src)
t0 = time()
mres = monodromy_solve(F, vec(E0), p0; max_loops_no_progress = 4, threading = true, show_progress = false)
println("n=$n (seed 1000+n): monodromy found ", nsolutions(mres), " solutions in ", round(time() - t0), " s; ", mres.returncode); flush(stdout)
serialize("results/op1_sols_n$(n)_b.jls", (parameters(mres), solutions(mres)))
t1 = time()
try
    ok = verify_solution_completeness(F, mres; threading = true, show_progress = false)
    println("trace test: ", ok, " in ", round(time() - t1), " s")
catch e
    println("trace test failed to run: ", e)
end
