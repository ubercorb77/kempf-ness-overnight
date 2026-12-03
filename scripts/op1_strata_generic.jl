# G37: exact stratification of the e_n escaping solutions by growth exponent |E| ~ eps^-g (slope between eps1, eps2)
using HomotopyContinuation, LinearAlgebra, Random, Printf
n = parse(Int, ARGS[1])
include_string(Main, replace(read("scripts/op1_hc_generic.jl", String), r"t0 = time\(\).*"s => ""))
mres = monodromy_solve(F, vec(E0), p0; target_solutions_count = Dict(3=>40, 4=>960, 5=>57216)[n], max_loops_no_progress = 5, threading = true, show_progress = false)
p1 = parameters(mres); du = I(n); dv = I(n)
scaled(ε) = (q = copy(p1); q[n*n+1:end] .*= ε; q)
cur, prev = solutions(mres), p1; snap = Dict{Float64, Vector{Vector{ComplexF64}}}()
for ε in (0.3, 0.1, 0.05, 0.03, 0.02)
    r = solve(F, cur; start_parameters = prev, target_parameters = scaled(ε), threading = true, show_progress = false)
    global cur = [solution(x) for x in path_results(r)]; global prev = scaled(ε); snap[ε] = cur
    println("eps=$ε: ", count(is_success, path_results(r)), " successful of ", length(cur))
end
nrm(s) = norm(s)
g = [log(nrm(snap[0.02][k]) / nrm(snap[0.03][k])) / log(1.5) for k in 1:length(cur)]
hist = Dict{Int, Int}(); for x in g; key = round(Int, x); hist[key] = get(hist, key, 0) + 1; end
println("growth exponents (|E| ~ eps^-g, rounded): ", sort(collect(hist)))
println("raw exponent quantiles: ", [round(quantile, digits = 2) for quantile in sort(g)[[1, end ÷ 4, end ÷ 2, 3end ÷ 4, end]]])
# x-profile of escaping ones by exponent
for gg in sort(unique(round.(Int, g)))
    gg == 0 && continue
    idx = findall(round.(Int, g) .== gg); prof = Dict{Any, Int}()
    for k in idx
        Em = reshape(snap[0.02][k], n, n); F_ = svd(Em); x = F_.U[:, 1]; y = conj(F_.V[:, 1])
        kx = findfirst(j -> abs(transpose(x) * du^j * x) > 1e-2, 0:n-1); ky = findfirst(j -> abs(transpose(y) * dv^j * y) > 1e-2, 0:n-1)
        rk = count(F_.S ./ F_.S[1] .> 1e-2)
        key = (rk, kx === nothing ? n : kx - 1, ky === nothing ? n : ky - 1); prof[key] = get(prof, key, 0) + 1
    end
    println("  exponent $gg: ", length(idx), " paths; (rank, #vanishing x-moments, #vanishing y-moments) => ", sort(collect(prof), by = x -> -x[2]))
end
# finite limits: sparsity pattern (block structure) of E at eps = 0.02 for g = 0 paths
pats = Dict{String, Int}()
for k in findall(round.(Int, g) .== 0)
    Em = reshape(snap[0.02][k], n, n)
    pat = join([join([abs(Em[i, j]) > 0.05 ? "X" : "." for j in 1:n]) for i in 1:n], " ")
    pats[pat] = get(pats, pat, 0) + 1
end
println("distinct finite-limit patterns: ", length(pats))
for (p, c) in sort(collect(pats), by = x -> -x[2])[1:min(15, end)]; println("  ", p, " : ", c); end
# block type of each finite limit: connected components of the bipartite support graph (rows <-> columns)
function blocktype(Em)
    S = abs.(Em) .> 0.05; seen = falses(n); sizes = Int[]
    for r0 in 1:n
        seen[r0] && continue
        rows = Set([r0]); cols = Set{Int}(); changed = true
        while changed
            changed = false
            for r in collect(rows), c in 1:n; if S[r, c] && !(c in cols); push!(cols, c); changed = true; end; end
            for c in collect(cols), r in 1:n; if S[r, c] && !(r in rows); push!(rows, r); changed = true; end; end
        end
        for r in rows; seen[r] = true; end; push!(sizes, length(rows))
    end
    Tuple(sort(sizes, rev = true))
end
bt = Dict{Any, Int}()
for k in findall(round.(Int, g) .== 0); key = blocktype(reshape(3 .* snap[0.02][k] .- 2 .* snap[0.03][k], n, n)); bt[key] = get(bt, key, 0) + 1; end
println("block types of finite limits: ", sort(collect(bt), by = x -> -x[2]))
