# n = 6 strata: monodromy to a known target count, save solutions, then stratify escapes (as op1_strata.jl)
# Usage: julia --project=jl -t 8 scripts/op1_strata_save.jl n target
using HomotopyContinuation, LinearAlgebra, Random, Printf, Serialization
n = parse(Int, ARGS[1]); target = parse(Int, ARGS[2])
include_string(Main, replace(read("scripts/op1_hc.jl", String), r"t0 = time\(\).*"s => ""))
t0 = time()
mres = monodromy_solve(F, vec(E0), p0; target_solutions_count = target, max_loops_no_progress = 5, threading = true, show_progress = false)
println("n=$n: ", nsolutions(mres), " solutions in ", round(time() - t0), " s"); flush(stdout)
p1 = parameters(mres); serialize("results/op1_sols_n$n.jls", (p1, solutions(mres)))
u1 = p1[1:n]; v1 = p1[n+1:2n]; du = Diagonal(u1); dv = Diagonal(v1)
scaled(ε) = (q = copy(p1); q[2n+1:end] .*= ε; q)
cur, prev = solutions(mres), p1; snap = Dict{Float64, Vector{Vector{ComplexF64}}}()
for ε in (0.3, 0.1, 0.05, 0.03, 0.02)
    r = solve(F, cur; start_parameters = prev, target_parameters = scaled(ε), threading = true, show_progress = false)
    global cur = [solution(x) for x in path_results(r)]; global prev = scaled(ε); snap[ε] = cur
    println("eps=$ε: ", count(is_success, path_results(r)), " successful of ", length(cur)); flush(stdout)
end
g = [log(norm(snap[0.02][k]) / norm(snap[0.03][k])) / log(1.5) for k in 1:length(cur)]
hist = Dict{Int, Int}(); for x in g; key = round(Int, x); hist[key] = get(hist, key, 0) + 1; end
println("growth exponents (|E| ~ eps^-g, rounded): ", sort(collect(hist)), "; finite expected 2^(n-1) n! = ", 2^(n-1) * factorial(n))
