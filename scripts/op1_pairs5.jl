# n = 5: anatomy of escape directions x, y by stratum (growth exponent), distinct directions, zero patterns
using HomotopyContinuation, LinearAlgebra, Random
n = 5
include_string(Main, replace(read("scripts/op1_hc.jl", String), r"t0 = time\(\).*"s => ""))
mres = monodromy_solve(F, vec(E0), p0; target_solutions_count = 3200, max_loops_no_progress = 5, threading = true, show_progress = false)
p1 = parameters(mres); u1 = p1[1:n]; v1 = p1[n+1:2n]
scaled(ε) = (q = copy(p1); q[2n+1:end] .*= ε; q)
cur, prev = solutions(mres), p1; snap = Dict()
for ε in (0.3, 0.1, 0.05, 0.03, 0.02)
    r = solve(F, cur; start_parameters = prev, target_parameters = scaled(ε), threading = true, show_progress = false)
    global cur = [solution(x) for x in path_results(r)]; global prev = scaled(ε); snap[ε] = cur
end
g = [log(norm(snap[0.02][k]) / norm(snap[0.03][k])) / log(1.5) for k in 1:length(cur)]
canon(x) = (i = argmax(abs.(x)); w = x ./ x[i]; w)          # projective normalization
function cluster(vs; tol = 2e-2)
    reps = Vector{Vector{ComplexF64}}()
    for v in vs; any(r -> norm(r - v) < tol || norm(r + v) < tol, reps) || push!(reps, v); end
    reps
end
for gg in (3, 2)
    idx = findall(round.(Int, g) .== gg)
    X = [canon(svd(reshape(snap[0.02][k], n, n)).U[:, 1]) for k in idx]
    Y = [canon(conj(svd(reshape(snap[0.02][k], n, n)).V[:, 1])) for k in idx]
    rx, ry = cluster(X), cluster(Y)
    zx = [count(abs.(r) .< 3e-2) for r in rx]; zy = [count(abs.(r) .< 3e-2) for r in ry]
    println("exponent $gg: ", length(idx), " escapes; distinct x directions ", length(rx), " (zero-count histogram ", [count(==(k), zx) for k in 0:2], "), distinct y ", length(ry), " (", [count(==(k), zy) for k in 0:2], ")")
end
