# check: at n = 4 the 32 escapes use x, y from the 8 + 8 Vandermonde sign classes, each (x, y) pair at most once
using HomotopyContinuation, LinearAlgebra, Random
n = 4
include_string(Main, replace(replace(read("scripts/op1_hc.jl", String), r"t0 = time\(\).*"s => ""), "E0 = (I + X) / (I - X)" => "E0 = ((I + X) / (I - X)) * Diagonal([-1; ones(n - 1)])"))
mres = monodromy_solve(F, vec(E0), p0; target_solutions_count = 224, max_loops_no_progress = 5, threading = true, show_progress = false)
p1 = parameters(mres); u1 = p1[1:n]; v1 = p1[n+1:2n]
scaled(ε) = (q = copy(p1); q[2n+1:end] .*= ε; q)
cur, prev = solutions(mres), p1
for ε in (0.3, 0.1, 0.05, 0.03, 0.02)
    r = solve(F, cur; start_parameters = prev, target_parameters = scaled(ε), threading = true, show_progress = false)
    global cur = [solution(x) for x in path_results(r)]; global prev = scaled(ε)
end
zu = [1 / prod(u1[i] - u1[j] for j in 1:n if j != i) for i in 1:n]; zv = [1 / prod(v1[i] - v1[j] for j in 1:n if j != i) for i in 1:n]
signs(x, z) = (w = x ./ sqrt.(z); w = w ./ w[1]; Tuple(round.(Int, real.(w))))   # x_i = s_i sqrt(z_i), sign pattern rel. to first entry
xs, ys, pairs = Set(), Set(), Dict()
for s in cur
    Em = reshape(s, n, n); norm(Em) < 100 && continue
    F_ = svd(Em); x = F_.U[:, 1]; y = conj(F_.V[:, 1])
    ax = abs.(x ./ sqrt.(zu)); ay = abs.(y ./ sqrt.(zv))
    okx = maximum(ax) / minimum(ax) < 1.05; oky = maximum(ay) / minimum(ay) < 1.05
    sx, sy = signs(x, zu), signs(y, zv); push!(xs, sx); push!(ys, sy); pairs[(sx, sy)] = get(pairs, (sx, sy), 0) + 1
    (okx && oky) || println("NOT on the Vandermonde point: ", round(maximum(ax) / minimum(ax), digits = 3), " ", round(maximum(ay) / minimum(ay), digits = 3))
end
println("det E0 = ", round(det(E0), digits = 3), "; escapes: ", sum(values(pairs)), "; distinct x sign classes ", length(xs), ", y classes ", length(ys), ", distinct pairs ", length(pairs), ", max multiplicity ", maximum(values(pairs)))
println("parity of pairs (prod of x signs * prod of y signs): ", unique([prod(k[1]) * prod(k[2]) for k in keys(pairs)]))
