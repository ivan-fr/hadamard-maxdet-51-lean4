#!/usr/bin/env julia
#=
Independent pure-stdlib Julia verifier for the n = 51 Ehlich Hadamard witness M_51.
Zero external packages required.

Run:
  julia --startup-file=no verifiers/verify_julia.jl
=#

const N = 51
const EXPECTED_DET = (BigInt(2) ^ 98) * (BigInt(3) ^ 29)
const EXPECTED_D = (BigInt(2) ^ 48) * (BigInt(3) ^ 29)
const CALTECH_OCT_2026_D = parse(BigInt, "17776121037665193653653203125")
const ORRICK_2019_D = parse(BigInt, "17240748636787425652496176509")
const KGREY_NOV22_2026_D = parse(BigInt, "19479739192299155866376989705")

ehlich_block(i::Int) = i <= 45 ? div((i - 1) % 15, 5) : 3

function bareiss_det(mat::Matrix{Int})::BigInt
    n = size(mat, 1)
    A = Matrix{BigInt}(mat)
    sign_val = BigInt(1)
    prev = BigInt(1)
    for k in 1:n
        if A[k, k] == 0
            piv = 0
            for r in (k + 1):n
                if A[r, k] != 0
                    piv = r
                    break
                end
            end
            piv == 0 && return BigInt(0)
            for c in 1:n
                A[k, c], A[piv, c] = A[piv, c], A[k, c]
            end
            sign_val = -sign_val
        end
        piv_val = A[k, k]
        for i in (k + 1):n
            aik = A[i, k]
            for j in (k + 1):n
                num = A[i, j] * piv_val - aik * A[k, j]
                q, r = divrem(num, prev)
                r == 0 || error("Bareiss divisibility failed at ($k, $i, $j)")
                A[i, j] = q
            end
        end
        prev = piv_val
    end
    return sign_val * A[n, n]
end

function main()
    t0 = time()
    root = dirname(dirname(abspath(@__FILE__)))
    path = joinpath(root, "witnesses", "M_51.txt")
    raw = filter(!isempty, strip.(readlines(path)))
    length(raw) == N || error("Expected $N rows, got $(length(raw))")

    M = Matrix{Int}(undef, N, N)
    for i in 1:N
        length(raw[i]) == N || error("Row $i has length $(length(raw[i]))")
        for j in 1:N
            ch = raw[i][j]
            if ch == '+'
                M[i, j] = 1
            elseif ch == '-'
                M[i, j] = -1
            else
                error("Invalid char '$ch' at ($i, $j)")
            end
        end
    end
    println("[OK] Loaded 51 x 51 +/-1 matrix from witnesses/M_51.txt")

    # 1. Exact Ehlich 4-block Gram identity
    G_row = M * transpose(M)
    G_col = transpose(M) * M
    for i in 1:N, j in 1:N
        exp = (i == j) ? 51 : ((ehlich_block(i) == ehlich_block(j)) ? 3 : -1)
        G_row[i, j] == exp || error("Gram mismatch at ($i, $j): $(G_row[i, j]) != $exp")
    end
    G_col != G_row || error("Expected M^T M != M M^T")
    println("[OK] Exact Ehlich Gram identity M_51 * M_51^T = G_Ehlich([15, 15, 15, 6]) verified.")

    # 2. Unique 6-block degree and 4-way profile inequivalence
    for i in 1:N
        d_row = count(j -> j != i && abs(G_row[i, j]) == 3, 1:N)
        d_col = count(j -> j != i && abs(G_col[i, j]) == 3, 1:N)
        exp_d = i >= 46 ? 5 : 14
        (d_row == exp_d && d_col == exp_d) || error("Unexpected |G|=3 degree at $i")
    end
    cnt_m_3 = 0
    cnt_mt_3 = 0
    cnt_mt_21 = 0
    for a in 46:51, b in (a + 1):51, c in (b + 1):51, d in (c + 1):51
        sm = sum(M[a, k] * M[b, k] * M[c, k] * M[d, k] for k in 1:N)
        smt = sum(M[k, a] * M[k, b] * M[k, c] * M[k, d] for k in 1:N)
        abs(sm) == 3 && (cnt_m_3 += 1)
        abs(smt) == 3 && (cnt_mt_3 += 1)
        abs(smt) == 21 && (cnt_mt_21 += 1)
    end
    (cnt_m_3 == 15 && cnt_mt_3 == 10 && cnt_mt_21 == 5) ||
        error("Unexpected 6-block P4 profile: ($cnt_m_3, $cnt_mt_3, $cnt_mt_21)")
    println("[OK] Hadamard inequivalence M_51 vs M_51^T verified (6-block P4: 15x{3} vs 10x{3}+5x{21}).")

    # 3. Direct exact BigInt Bareiss determinant
    det_M = bareiss_det(M)
    det_M == EXPECTED_DET || error("det(M_51) mismatch: $det_M != $EXPECTED_DET")
    D_val, rem_val = divrem(abs(det_M), BigInt(2) ^ 50)
    rem_val == 0 || error("det not divisible by 2^50")
    D_val == EXPECTED_D || error("D(M_51) mismatch")
    D_val == BigInt(2916) * (BigInt(12) ^ 23) || error("2916 * 12^23 factorization mismatch")
    (KGREY_NOV22_2026_D > D_val && D_val > CALTECH_OCT_2026_D && CALTECH_OCT_2026_D > ORRICK_2019_D) || error("Benchmark ordering failed")

    dt = round(time() - t0; digits = 3)
    println("[OK] Direct BigInt Bareiss determinant verified: det(M_51) = +2^98 * 3^29 = $det_M")
    println("[OK] D(M_51) = $D_val = 2916 * 12^23 (kgrey Nov 22 > M_51 > Caltech Oct 2026 > Orrick 2019)")
    println("ALL JULIA EXACT CHECKS PASSED in $(dt)s.")
    flush(stdout)
end

main()
