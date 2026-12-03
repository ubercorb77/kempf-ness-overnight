# G36: anatomy of the e_n solutions that escape to infinity as b -> eps b (n = 4 by default)
using HomotopyContinuation, LinearAlgebra, Random, Printf
n = length(ARGS) > 0 ? parse(Int, ARGS[1]) : 4
include_string(Main, replace(read("scripts/op1_hc.jl", String), r"t0 = time\(\).*"s => ""))  # reuse system + start pair
mres = monodromy_solve(F, vec(E0), p0; target_solutions_count = (n == 4 ? 224 : n == 5 ? 3200 : nothing), max_loops_no_progress = 5, threading = true, show_progress = false)
println("n=$n solutions: ", nsolutions(mres))
p1 = parameters(mres); u1 = p1[1:n]; v1 = p1[n+1:2n]
scaled(ε) = (q = copy(p1); q[2n+1:end] .*= ε; q)
sols = solutions(mres); cur = sols; prev = p1
norms = Dict{Float64, Vector{Float64}}(); last = nothing
for ε in (1e-1, 1e-2, 1e-3, 1e-4)
    r = solve(F, cur; start_parameters = prev, target_parameters = scaled(ε), threading = true, show_progress = false)
    global cur = [solution(x) for x in path_results(r)]; global prev = scaled(ε)
    norms[ε] = [maximum(abs.(s)) for s in cur]; global last = cur
end
big = findall(norms[1e-4] .> 50)
println("escaping (max|E_ij| > 50 at eps=1e-4): ", length(big))
profiles = Dict{Any, Int}()
du = Diagonal(u1); dv = Diagonal(v1)
for k in big
    Em = reshape(last[k], n, n); F_ = svd(Em); sv = F_.S ./ F_.S[1]
    rk = count(sv .> 1e-3)
    x = F_.U[:, 1]; y = conj(F_.V[:, 1])
    px = Tuple(abs(transpose(x) * du^j * x) < 1e-3 for j in 0:n-1)
    py = Tuple(abs(transpose(y) * dv^j * y) < 1e-3 for j in 0:n-1)
    key = (rk, px, py, round(log10(norms[1e-2][k] / norms[1e-1][k]), digits = 0))
    profiles[key] = get(profiles, key, 0) + 1
end
println("profiles (numerical rank of limit, x^T Du^j x = 0 for j=0..n-1, same for y, growth decade exponent 0.1->0.01): count")
for (k, c) in sort(collect(profiles), by = x -> -x[2]); println("  ", k, " : ", c); end
