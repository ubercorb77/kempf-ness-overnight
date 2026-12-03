# G33 / G29: monodromy count of critical points of f(E) = tr(D_u E D_v E^T) + tr(b^T E) on SO(n,C), and the eps -> 0 degeneration.
# Lagrange form: E^T E = I (upper triangle incl. diagonal), skew(E^T G) = 0 with G = 2 (u v^T) .* E + b.  n^2 equations, n^2 unknowns.
# Usage: julia --project=jl -t 8 scripts/op1_hc.jl n [expected] [degen]
using HomotopyContinuation, LinearAlgebra, Random
n = parse(Int, ARGS[1]); expected = (length(ARGS) > 1 && ARGS[2] != "0") ? parse(Int, ARGS[2]) : nothing; degen = length(ARGS) > 2 && ARGS[3] == "degen"; maxnp = length(ARGS) > 3 ? parse(Int, ARGS[4]) : 10
Random.seed!(n)
@var e[1:n, 1:n] a[1:n, 1:n] b[1:n, 1:n]
E = e; G = 2 .* a .* E .+ b
O = transpose(E) * E - I; S = transpose(E) * G
eqs = [O[i, j] for i in 1:n for j in i:n]; append!(eqs, [S[i, j] - S[j, i] for i in 1:n for j in i+1:n])
F = System(eqs; variables = vec(e), parameters = [vec(a); vec(b)])
# start pair: random E0 in SO(n,C) via Cayley, random u, v, b solved (least norm) from the linear critical condition
K = randn(ComplexF64, n, n); X = K - transpose(K); E0 = (I + X) / (I - X)
u0, v0 = randn(ComplexF64, n), randn(ComplexF64, n)
a0 = randn(ComplexF64, n, n); A0 = 2 .* a0 .* E0
rows = Vector{Vector{ComplexF64}}(); rhs = ComplexF64[]
for i in 1:n, j in i+1:n   # (E0^T b)_{ij} - (E0^T b)_{ji} = -[(E0^T A0)_{ij} - (E0^T A0)_{ji}]
    r = zeros(ComplexF64, n, n)
    for k in 1:n; r[k, j] += E0[k, i]; r[k, i] -= E0[k, j]; end
    push!(rows, vec(r)); T = transpose(E0) * A0; push!(rhs, -(T[i, j] - T[j, i]))
end
M = permutedims(hcat(rows...)); b0 = reshape(M \ rhs + nullspace(M) * randn(ComplexF64, size(nullspace(M), 2)), n, n)
p0 = [vec(a0); vec(b0)]
println("start residual: ", norm(F(vec(E0), p0)))
t0 = time()
mres = monodromy_solve(F, vec(E0), p0; target_solutions_count = expected, max_loops_no_progress = maxnp, threading = true, show_progress = false)
println("n=$n: monodromy found ", nsolutions(mres), " solutions in ", round(time() - t0, digits = 1), " s; ", mres)
if degen
    # degenerate the linear term: b -> eps * b, eps = 1e-6
    p1 = parameters(mres); p2 = copy(p1); p2[2n+1:end] .*= 1e-6
    r = solve(F, solutions(mres); start_parameters = p1, target_parameters = p2, threading = true, show_progress = false)
    fin = solutions(r; only_nonsingular = false)
    isperm(Em) = all(x -> abs(x) < 1e-3 || abs(abs(x) - 1) < 1e-3, Em) && all(sum(abs.(Em) .> 0.5; dims = 1) .== 1)
    np = count(s -> isperm(reshape(s, n, n)), fin)
    println("path stats: nresults ", nresults(r; only_nonsingular = false), ", at_infinity ", nat_infinity(r), ", failed ", nfailed(r), ", singular ", nsingular(r))
    println("degeneration eps=1e-6: finite endpoints ", length(fin), ", at signed permutations ", np,
            ", diverged/at infinity ", nsolutions(mres) - length(fin), "; 2^(n-1) n! = ", 2^(n-1) * factorial(n))
    big = [maximum(abs.(s)) for s in solutions(r; only_nonsingular = false) if maximum(abs.(s)) > 10]
    println("large finite endpoints: ", length(big))
end
open("results/op1_hc_generic_n$(n)_count.txt", "w") do io; println(io, "n=$n solutions=$(nsolutions(mres))"); end
