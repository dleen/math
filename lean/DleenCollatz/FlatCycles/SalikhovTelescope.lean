import Mathlib

/-!
# Paper 20, Appendix A: the universal creative-telescoping identity

The integrand is written in the variable `ω = t - 12 t^2`, where Salikhov's
`u = x(70-x)` is `58800 ω` and `x = 840 t`.  Then
`q(ω) = (1-48ω)(1-49ω)(1-50ω) = P(u)/(1176·1200·1225)`.

`telescope_identity` is a single polynomial identity in `ℤ[X]`, valid for every
index `n ≥ 1` (the index enters only through the constant polynomial `N = n`).
It replaces the 24 finite interpolation witnesses: no rank or interpolation
argument is needed.
-/

namespace Collatz.FlatCycles.SalikhovEffective

open Polynomial

noncomputable section

/-- `q(ω) = (1-48ω)(1-49ω)(1-50ω)`. -/
def q : ℤ[X] := (1 - 48*X)*(1 - 49*X)*(1 - 50*X)

/-- The reduction operator: `D M g / ω^(M+1)` is the `t`-derivative of
`(1-24t) g(ω)/ω^M` (up to the factor `(1-24t)` bookkeeping, see the integral module). -/
def D (M : ℕ) (g : ℤ[X]) : ℤ[X] :=
  (1 - 48*X)*(X*derivative g - (M : ℤ[X])*g) - 24*X*g

/-- Recurrence coefficients (Salikhov's `c_j`, rescaled by `8,4,2,1`). -/
def cpZ0 (n : ℤ) : ℤ := 8*(5274 + 23653*n + 37814*n^2 + 27569*n^3 + 9310*n^4 + 1176*n^5)
def cpZ1 (n : ℤ) : ℤ := 4*(-161586 - 100675*n + 146447*n^2 + 168746*n^3 + 59388*n^4 + 7056*n^5)
def cpZ2 (n : ℤ) : ℤ := 2*(-749465280 - 2806058754*n - 3743005469*n^2 - 2318238187*n^3 -
  679650090*n^4 - 76222440*n^5)
def cpZ3 (n : ℤ) : ℤ := 113040 + 414036*n + 534268*n^2 + 317376*n^3 + 88592*n^4 + 9408*n^5

section witness
variable (N : ℤ[X])

/-- The universal witness, with coefficients polynomial in `N`. -/
def Vw : ℤ[X] :=
  (C (-18840) + C (-62726)*N^1 + C (-68136)*N^2 + C (-30184)*N^3 + C (-4704)*N^4)*X^0 +
  (C (8975376) + C (29808060)*N^1 + C (32241438)*N^2 + C (14197260)*N^3 + C (2194416)*N^4)*X^1 +
  (C (-1583193636) + C (-5256066216)*N^1 + C (-5681739238)*N^2 + C (-2499839468)*N^3 + C (-385965552)*N^4)*X^2 +
  (C (136780391664) + C (454764625272)*N^1 + C (492831949806)*N^2 + C (217618278444)*N^3 + C (33769162224)*N^4)*X^3 +
  (C (-5848279450668) + C (-19550251818706)*N^1 + C (-21383032145762)*N^2 + C (-9565263408876)*N^3 + C (-1510725296304)*N^4)*X^4 +
  (C (74467690340616) + C (258295489969020)*N^1 + C (299724905718420)*N^2 + C (144765416124168)*N^3 + C (25121638029600)*N^4)*X^5 +
  (C (3344547037490400) + C (10637111300331600)*N^1 + C (10634925933886800)*N^2 + C (4137222145392000)*N^3 + C (522596481523200)*N^4)*X^6 +
  (C (-138653578022400000) + C (-450290842881600000)*N^1 + C (-468207955027680000)*N^2 + C (-194378642488800000)*N^3 + C (-27524444734080000)*N^4)*X^7 +
  (C (1532049748992000000) + C (4998678241536000000)*N^1 + C (5241550954752000000)*N^2 + C (2204828849664000000)*N^3 + C (318770436096000000)*N^4)*X^8

/-- Its formal derivative when `N` is constant. -/
def Vwd : ℤ[X] :=
  (C (8975376) + C (29808060)*N^1 + C (32241438)*N^2 + C (14197260)*N^3 + C (2194416)*N^4)*(1*X^0) +
  (C (-1583193636) + C (-5256066216)*N^1 + C (-5681739238)*N^2 + C (-2499839468)*N^3 + C (-385965552)*N^4)*(2*X^1) +
  (C (136780391664) + C (454764625272)*N^1 + C (492831949806)*N^2 + C (217618278444)*N^3 + C (33769162224)*N^4)*(3*X^2) +
  (C (-5848279450668) + C (-19550251818706)*N^1 + C (-21383032145762)*N^2 + C (-9565263408876)*N^3 + C (-1510725296304)*N^4)*(4*X^3) +
  (C (74467690340616) + C (258295489969020)*N^1 + C (299724905718420)*N^2 + C (144765416124168)*N^3 + C (25121638029600)*N^4)*(5*X^4) +
  (C (3344547037490400) + C (10637111300331600)*N^1 + C (10634925933886800)*N^2 + C (4137222145392000)*N^3 + C (522596481523200)*N^4)*(6*X^5) +
  (C (-138653578022400000) + C (-450290842881600000)*N^1 + C (-468207955027680000)*N^2 + C (-194378642488800000)*N^3 + C (-27524444734080000)*N^4)*(7*X^6) +
  (C (1532049748992000000) + C (4998678241536000000)*N^1 + C (5241550954752000000)*N^2 + C (2204828849664000000)*N^3 + C (318770436096000000)*N^4)*(8*X^7)

end witness

def V (n : ℕ) : ℤ[X] := Vw (n : ℤ[X])

theorem derivative_Vw (N : ℤ[X]) (hN : derivative N = 0) : derivative (Vw N) = Vwd N := by
  simp only [Vw, Vwd, derivative_add, derivative_mul, derivative_X_pow, hN, derivative_C, derivative_X,
    derivative_pow, one_mul, mul_one, zero_mul, mul_zero, zero_add, add_zero, map_natCast]
  ring

theorem derivative_q : derivative q = -147 + 14404*X - 352800*X^2 := by
  simp only [q, derivative_mul, derivative_sub, derivative_one, derivative_X,
    derivative_ofNat]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The reduced telescoping identity. -/
theorem reduced_identity (N : ℤ[X]) :
    (1 - 48*X)*(X*Vwd N*q + N*X*Vw N*(-147 + 14404*X - 352800*X^2) - (2*N+6)*Vw N*q)
      - 24*X*Vw N*q =
    q*((8*(5274 + 23653*N + 37814*N^2 + 27569*N^3 + 9310*N^4 + 1176*N^5))*X^6 +
      (4*(-161586 - 100675*N + 146447*N^2 + 168746*N^3 + 59388*N^4 + 7056*N^5))*q*X^4 +
      (2*(-749465280 - 2806058754*N - 3743005469*N^2 - 2318238187*N^3 -
        679650090*N^4 - 76222440*N^5))*q^2*X^2 +
      (113040 + 414036*N + 534268*N^2 + 317376*N^3 + 88592*N^4 + 9408*N^5)*q^3) := by
  unfold Vw Vwd q
  simp only [map_neg, Polynomial.C_ofNat]
  ring

end
end Collatz.FlatCycles.SalikhovEffective

