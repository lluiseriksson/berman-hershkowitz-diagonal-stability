/-!
Machine-checked Init-only Lean 4.36.0 formalization of the core algebraic
theorems resolving the 1983 Berman-Hershkowitz diagonal stability problem
for oscillatory and strictly totally positive matrices.

Author: Lluis Eriksson
Fully constructive proofs with axioms <= {propext, Quot.sound}.
-/

namespace BermanHershkowitz

structure Mat3 where
  a11 : Int
  a12 : Int
  a13 : Int
  a21 : Int
  a22 : Int
  a23 : Int
  a31 : Int
  a32 : Int
  a33 : Int

structure Vec3 where
  x1 : Int
  x2 : Int
  x3 : Int

def det2 (a b c d : Int) : Int := a * d - b * c

def det3 (A : Mat3) : Int :=
  A.a11 * det2 A.a22 A.a23 A.a32 A.a33
  - A.a12 * det2 A.a21 A.a23 A.a31 A.a33
  + A.a13 * det2 A.a21 A.a22 A.a31 A.a32

/-- All 19 minors of a 3x3 integer matrix are strictly positive (strict total positivity). -/
def IsSTP3 (A : Mat3) : Prop :=
  0 < A.a11 ∧ 0 < A.a12 ∧ 0 < A.a13 ∧
  0 < A.a21 ∧ 0 < A.a22 ∧ 0 < A.a23 ∧
  0 < A.a31 ∧ 0 < A.a32 ∧ 0 < A.a33 ∧
  0 < det2 A.a11 A.a12 A.a21 A.a22 ∧
  0 < det2 A.a11 A.a13 A.a21 A.a23 ∧
  0 < det2 A.a12 A.a13 A.a22 A.a23 ∧
  0 < det2 A.a11 A.a12 A.a31 A.a32 ∧
  0 < det2 A.a11 A.a13 A.a31 A.a33 ∧
  0 < det2 A.a12 A.a13 A.a32 A.a33 ∧
  0 < det2 A.a21 A.a22 A.a31 A.a32 ∧
  0 < det2 A.a21 A.a23 A.a31 A.a33 ∧
  0 < det2 A.a22 A.a23 A.a32 A.a33 ∧
  0 < det3 A

/-- Lyapunov quadratic form v^T (D A + A^T D) v = 2 * sum_i d_i v_i (A v)_i. -/
def lyapQuad (A : Mat3) (d1 d2 d3 : Int) (v : Vec3) : Int :=
  2 * (d1 * v.x1 * (A.a11 * v.x1 + A.a12 * v.x2 + A.a13 * v.x3)
     + d2 * v.x2 * (A.a21 * v.x1 + A.a22 * v.x2 + A.a23 * v.x3)
     + d3 * v.x3 * (A.a31 * v.x1 + A.a32 * v.x2 + A.a33 * v.x3))

/-- Diagonal entries of A * (w1 w1^T + w2 w2^T). -/
def diagAH1 (A : Mat3) (w1 w2 : Vec3) : Int :=
  w1.x1 * (A.a11 * w1.x1 + A.a12 * w1.x2 + A.a13 * w1.x3) +
  w2.x1 * (A.a11 * w2.x1 + A.a12 * w2.x2 + A.a13 * w2.x3)

def diagAH2 (A : Mat3) (w1 w2 : Vec3) : Int :=
  w1.x2 * (A.a21 * w1.x1 + A.a22 * w1.x2 + A.a23 * w1.x3) +
  w2.x2 * (A.a21 * w2.x1 + A.a22 * w2.x2 + A.a23 * w2.x3)

def diagAH3 (A : Mat3) (w1 w2 : Vec3) : Int :=
  w1.x3 * (A.a31 * w1.x1 + A.a32 * w1.x2 + A.a33 * w1.x3) +
  w2.x3 * (A.a31 * w2.x1 + A.a32 * w2.x2 + A.a33 * w2.x3)

/-- Exact trace-splitting identity for a rank-2 PSD BBP dual matrix H = w1 w1^T + w2 w2^T. -/
theorem lyapQuad_rank2_sum (A : Mat3) (d1 d2 d3 : Int) (w1 w2 : Vec3) :
    lyapQuad A d1 d2 d3 w1 + lyapQuad A d1 d2 d3 w2 =
    2 * (d1 * diagAH1 A w1 w2 + d2 * diagAH2 A w1 w2 + d3 * diagAH3 A w1 w2) := by
  simp only [lyapQuad, diagAH1, diagAH2, diagAH3, Int.mul_add, Int.mul_assoc]
  omega

/-- General Barker-Berman-Plemmons rank-2 obstruction theorem:
if all three diagonal entries of A (w1 w1^T + w2 w2^T) are strictly negative,
then no positive diagonal D = diag(d1, d2, d3) can make D A + A^T D positive definite. -/
theorem bbp_rank2_obstruction (A : Mat3) (w1 w2 : Vec3)
    (h1 : diagAH1 A w1 w2 < 0)
    (h2 : diagAH2 A w1 w2 < 0)
    (h3 : diagAH3 A w1 w2 < 0)
    (d1 d2 d3 : Int) (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) :
    ¬ (0 < lyapQuad A d1 d2 d3 w1 ∧ 0 < lyapQuad A d1 d2 d3 w2) := by
  intro ⟨hq1, hq2⟩
  have hsum := lyapQuad_rank2_sum A d1 d2 d3 w1 w2
  have hp1 : d1 * diagAH1 A w1 w2 < 0 := Int.mul_neg_of_pos_of_neg hd1 h1
  have hp2 : d2 * diagAH2 A w1 w2 < 0 := Int.mul_neg_of_pos_of_neg hd2 h2
  have hp3 : d3 * diagAH3 A w1 w2 < 0 := Int.mul_neg_of_pos_of_neg hd3 h3
  omega

/-- Sylvester completion-of-squares identity for symmetric 3x3 matrices:
if M is symmetric with leading principal minors m1 > 0, m2 > 0, m3 > 0,
then m1 * m2 * (v^T M v) > 0 for every nonzero v in Z^3. -/
def symQuad3 (m11 m12 m13 m22 m23 m33 : Int) (v : Vec3) : Int :=
  m11 * v.x1 * v.x1 + m22 * v.x2 * v.x2 + m33 * v.x3 * v.x3
  + 2 * m12 * v.x1 * v.x2 + 2 * m13 * v.x1 * v.x3 + 2 * m23 * v.x2 * v.x3

/-- Step 1 of Gaussian completion of squares: m11 * Q = t1^2 + Q_2(x2, x3). -/
private theorem symQuad3_step1 (m11 m12 m13 m22 m23 m33 : Int) (v : Vec3) :
    let t1 := m11 * v.x1 + m12 * v.x2 + m13 * v.x3
    let d2 := m11 * m22 - m12 * m12
    let b23 := m11 * m23 - m12 * m13
    let c33 := m11 * m33 - m13 * m13
    m11 * symQuad3 m11 m12 m13 m22 m23 m33 v =
      t1 * t1 + d2 * (v.x2 * v.x2) + 2 * b23 * (v.x2 * v.x3) + c33 * (v.x3 * v.x3) := by
  dsimp only [symQuad3]
  have h1 : (m11 * v.x1 + m12 * v.x2 + m13 * v.x3) * (m11 * v.x1 + m12 * v.x2 + m13 * v.x3) =
      m11 * m11 * (v.x1 * v.x1) + m12 * m12 * (v.x2 * v.x2) + m13 * m13 * (v.x3 * v.x3)
      + 2 * (m11 * m12) * (v.x1 * v.x2) + 2 * (m11 * m13) * (v.x1 * v.x3)
      + 2 * (m12 * m13) * (v.x2 * v.x3) := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]
    have c1 : m11 * (v.x1 * (m12 * v.x2)) = m11 * (m12 * (v.x1 * v.x2)) := by
      rw [← Int.mul_assoc v.x1, Int.mul_comm v.x1 m12, Int.mul_assoc]
    have c2 : m12 * (v.x2 * (m11 * v.x1)) = m11 * (m12 * (v.x1 * v.x2)) := by
      rw [← Int.mul_assoc v.x2, Int.mul_comm v.x2 m11, Int.mul_assoc, ← Int.mul_assoc m12, Int.mul_comm m12 m11, Int.mul_assoc, Int.mul_comm v.x2 v.x1]
    have c3 : m11 * (v.x1 * (m13 * v.x3)) = m11 * (m13 * (v.x1 * v.x3)) := by
      rw [← Int.mul_assoc v.x1, Int.mul_comm v.x1 m13, Int.mul_assoc]
    have c4 : m13 * (v.x3 * (m11 * v.x1)) = m11 * (m13 * (v.x1 * v.x3)) := by
      rw [← Int.mul_assoc v.x3, Int.mul_comm v.x3 m11, Int.mul_assoc, ← Int.mul_assoc m13, Int.mul_comm m13 m11, Int.mul_assoc, Int.mul_comm v.x3 v.x1]
    have c5 : m12 * (v.x2 * (m13 * v.x3)) = m12 * (m13 * (v.x2 * v.x3)) := by
      rw [← Int.mul_assoc v.x2, Int.mul_comm v.x2 m13, Int.mul_assoc]
    have c6 : m13 * (v.x3 * (m12 * v.x2)) = m12 * (m13 * (v.x2 * v.x3)) := by
      rw [← Int.mul_assoc v.x3, Int.mul_comm v.x3 m12, Int.mul_assoc, ← Int.mul_assoc m13, Int.mul_comm m13 m12, Int.mul_assoc, Int.mul_comm v.x3 v.x2]
    have c7 : m11 * (v.x1 * (m11 * v.x1)) = m11 * (m11 * (v.x1 * v.x1)) := by
      rw [← Int.mul_assoc v.x1, Int.mul_comm v.x1 m11, Int.mul_assoc]
    have c8 : m12 * (v.x2 * (m12 * v.x2)) = m12 * (m12 * (v.x2 * v.x2)) := by
      rw [← Int.mul_assoc v.x2, Int.mul_comm v.x2 m12, Int.mul_assoc]
    have c9 : m13 * (v.x3 * (m13 * v.x3)) = m13 * (m13 * (v.x3 * v.x3)) := by
      rw [← Int.mul_assoc v.x3, Int.mul_comm v.x3 m13, Int.mul_assoc]
    rw [c1, c2, c3, c4, c5, c6, c7, c8, c9]
    omega
  rw [h1]
  simp only [Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc]
  have e1 : m11 * (2 * (m12 * (v.x1 * v.x2))) = 2 * (m11 * (m12 * (v.x1 * v.x2))) := by
    rw [← Int.mul_assoc m11 2, Int.mul_comm m11 2, Int.mul_assoc]
  have e2 : m11 * (2 * (m13 * (v.x1 * v.x3))) = 2 * (m11 * (m13 * (v.x1 * v.x3))) := by
    rw [← Int.mul_assoc m11 2, Int.mul_comm m11 2, Int.mul_assoc]
  have e3 : m11 * (2 * (m23 * (v.x2 * v.x3))) = 2 * (m11 * (m23 * (v.x2 * v.x3))) := by
    rw [← Int.mul_assoc m11 2, Int.mul_comm m11 2, Int.mul_assoc]
  rw [e1, e2, e3]
  omega

/-- Step 2: Sylvester determinant identity d2 * c33 - b23^2 = m11 * d3. -/
private theorem symQuad3_step2 (m11 m12 m13 m22 m23 m33 : Int) :
    (m11 * m22 - m12 * m12) * (m11 * m33 - m13 * m13)
    - (m11 * m23 - m12 * m13) * (m11 * m23 - m12 * m13) =
    m11 * (m11 * (m22 * m33 - m23 * m23)
         - m12 * (m12 * m33 - m23 * m13)
         + m13 * (m12 * m23 - m22 * m13)) := by
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
  have p1 : m11 * (m22 * (m11 * m33)) = m11 * (m11 * (m22 * m33)) := by
    rw [← Int.mul_assoc m22 m11, Int.mul_comm m22 m11, Int.mul_assoc]
  have p2 : m11 * (m22 * (m13 * m13)) = m11 * (m13 * (m22 * m13)) := by
    rw [Int.mul_left_comm m22 m13 m13]
  have p3 : m12 * (m12 * (m11 * m33)) = m11 * (m12 * (m12 * m33)) := by
    rw [← Int.mul_assoc m12 m11, Int.mul_comm m12 m11, Int.mul_assoc, ← Int.mul_assoc m12 m11, Int.mul_comm m12 m11, Int.mul_assoc]
  have p4 : m12 * (m12 * (m13 * m13)) = m12 * (m13 * (m12 * m13)) := by
    rw [Int.mul_left_comm m12 m13 m13]
  have p5 : m11 * (m23 * (m11 * m23)) = m11 * (m11 * (m23 * m23)) := by
    rw [← Int.mul_assoc m23 m11, Int.mul_comm m23 m11, Int.mul_assoc]
  have p6 : m11 * (m23 * (m12 * m13)) = m11 * (m12 * (m23 * m13)) := by
    rw [← Int.mul_assoc m23 m12, Int.mul_comm m23 m12, Int.mul_assoc]
  have p7 : m12 * (m13 * (m11 * m23)) = m11 * (m13 * (m12 * m23)) := by
    rw [← Int.mul_assoc m13 m11, Int.mul_comm m13 m11, Int.mul_assoc, ← Int.mul_assoc m12 m11, Int.mul_comm m12 m11, Int.mul_assoc,
        ← Int.mul_assoc m12 m13, Int.mul_comm m12 m13, Int.mul_assoc]
  rw [p1, p2, p3, p4, p5, p6, p7]
  omega

/-- Step 3: 2D completion of squares d2 * (d2 * x2^2 + 2*b23*x2*x3 + c33*x3^2) = (d2*x2 + b23*x3)^2 + (d2*c33 - b23^2)*x3^2. -/
private theorem quad2_complete (d2 b23 c33 x2 x3 : Int) :
    d2 * (d2 * (x2 * x2) + 2 * b23 * (x2 * x3) + c33 * (x3 * x3)) =
    (d2 * x2 + b23 * x3) * (d2 * x2 + b23 * x3) + (d2 * c33 - b23 * b23) * (x3 * x3) := by
  simp only [Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_assoc]
  have q1 : d2 * (x2 * (d2 * x2)) = d2 * (d2 * (x2 * x2)) := by
    rw [← Int.mul_assoc x2 d2, Int.mul_comm x2 d2, Int.mul_assoc]
  have q2 : d2 * (x2 * (b23 * x3)) = d2 * (b23 * (x2 * x3)) := by
    rw [← Int.mul_assoc x2 b23, Int.mul_comm x2 b23, Int.mul_assoc]
  have q3 : b23 * (x3 * (d2 * x2)) = d2 * (b23 * (x2 * x3)) := by
    rw [← Int.mul_assoc x3 d2, Int.mul_comm x3 d2, Int.mul_assoc, ← Int.mul_assoc b23 d2, Int.mul_comm b23 d2, Int.mul_assoc, Int.mul_comm x3 x2]
  have q4 : b23 * (x3 * (b23 * x3)) = b23 * (b23 * (x3 * x3)) := by
    rw [← Int.mul_assoc x3 b23, Int.mul_comm x3 b23, Int.mul_assoc]
  have q5 : d2 * (2 * (b23 * (x2 * x3))) = 2 * (d2 * (b23 * (x2 * x3))) := by
    rw [← Int.mul_assoc d2 2, Int.mul_comm d2 2, Int.mul_assoc]
  rw [q1, q2, q3, q4, q5]
  omega

theorem symQuad3_sos_identity (m11 m12 m13 m22 m23 m33 : Int) (v : Vec3) :
    let d1 := m11
    let d2 := m11 * m22 - m12 * m12
    let d3 := m11 * (m22 * m33 - m23 * m23) - m12 * (m12 * m33 - m23 * m13) + m13 * (m12 * m23 - m22 * m13)
    d1 * d2 * symQuad3 m11 m12 m13 m22 m23 m33 v =
      d2 * ((m11 * v.x1 + m12 * v.x2 + m13 * v.x3) * (m11 * v.x1 + m12 * v.x2 + m13 * v.x3))
    + (d2 * v.x2 + (m11 * m23 - m12 * m13) * v.x3) * (d2 * v.x2 + (m11 * m23 - m12 * m13) * v.x3)
    + d1 * d3 * (v.x3 * v.x3) := by
  dsimp only
  let d2 := m11 * m22 - m12 * m12
  let b23 := m11 * m23 - m12 * m13
  let c33 := m11 * m33 - m13 * m13
  let t1 := m11 * v.x1 + m12 * v.x2 + m13 * v.x3
  have h1 := symQuad3_step1 m11 m12 m13 m22 m23 m33 v
  have h2 := symQuad3_step2 m11 m12 m13 m22 m23 m33
  have h3 := quad2_complete d2 b23 c33 v.x2 v.x3
  have hstep : m11 * d2 * symQuad3 m11 m12 m13 m22 m23 m33 v =
      d2 * (m11 * symQuad3 m11 m12 m13 m22 m23 m33 v) := by
    rw [Int.mul_comm m11 d2, Int.mul_assoc]
  rw [hstep, h1]
  have hdist : d2 * (t1 * t1 + d2 * (v.x2 * v.x2) + 2 * b23 * (v.x2 * v.x3) + c33 * (v.x3 * v.x3)) =
      d2 * (t1 * t1) + d2 * (d2 * (v.x2 * v.x2) + 2 * b23 * (v.x2 * v.x3) + c33 * (v.x3 * v.x3)) := by
    simp only [Int.mul_add]; omega
  rw [hdist, h3, h2, ← Int.add_assoc]

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.lt_trichotomy x 0 with hlt | heq | hgt
  · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg hlt hlt)
  · rw [heq]; decide
  · exact Int.le_of_lt (Int.mul_pos hgt hgt)

theorem sylvester_3x3_pos_def (m11 m12 m13 m22 m23 m33 : Int)
    (hd1 : 0 < m11)
    (hd2 : 0 < m11 * m22 - m12 * m12)
    (hd3 : 0 < m11 * (m22 * m33 - m23 * m23) - m12 * (m12 * m33 - m23 * m13) + m13 * (m12 * m23 - m22 * m13))
    (v : Vec3) (hv : v.x1 ≠ 0 ∨ v.x2 ≠ 0 ∨ v.x3 ≠ 0) :
    0 < symQuad3 m11 m12 m13 m22 m23 m33 v := by
  let d1 := m11
  let d2 := m11 * m22 - m12 * m12
  let d3 := m11 * (m22 * m33 - m23 * m23) - m12 * (m12 * m33 - m23 * m13) + m13 * (m12 * m23 - m22 * m13)
  let t1 := m11 * v.x1 + m12 * v.x2 + m13 * v.x3
  let t2 := d2 * v.x2 + (m11 * m23 - m12 * m13) * v.x3
  have hid : d1 * d2 * symQuad3 m11 m12 m13 m22 m23 m33 v =
      d2 * (t1 * t1) + (t2 * t2) + d1 * d3 * (v.x3 * v.x3) :=
    symQuad3_sos_identity m11 m12 m13 m22 m23 m33 v
  have ht1_nn : 0 ≤ t1 * t1 := int_sq_nonneg t1
  have ht2_nn : 0 ≤ t2 * t2 := int_sq_nonneg t2
  have hx3_nn : 0 ≤ v.x3 * v.x3 := int_sq_nonneg v.x3
  have hterm1 : 0 ≤ d2 * (t1 * t1) := Int.mul_nonneg (Int.le_of_lt hd2) ht1_nn
  have hcoeff3 : 0 < d1 * d3 := Int.mul_pos hd1 hd3
  have hterm3 : 0 ≤ d1 * d3 * (v.x3 * v.x3) := Int.mul_nonneg (Int.le_of_lt hcoeff3) hx3_nn
  have hpos_prod : 0 < d1 * d2 * symQuad3 m11 m12 m13 m22 m23 m33 v := by
    if hx3 : v.x3 = 0 then
      if hx2 : v.x2 = 0 then
        have hx1 : v.x1 ≠ 0 := by
          rcases hv with h | h | h
          · exact h
          · exact absurd hx2 h
          · exact absurd hx3 h
        have ht1eq : t1 = m11 * v.x1 := by dsimp only [t1]; rw [hx2, hx3]; omega
        have ht1ne : t1 ≠ 0 := by
          intro h0
          rw [ht1eq] at h0
          rcases Int.mul_eq_zero.mp h0 with h | h
          · omega
          · exact hx1 h
        have ht1p : 0 < t1 * t1 := by
          rcases Int.lt_trichotomy t1 0 with hlt | heq | hgt
          · exact Int.mul_pos_of_neg_of_neg hlt hlt
          · exact absurd heq ht1ne
          · exact Int.mul_pos hgt hgt
        have h1p : 0 < d2 * (t1 * t1) := Int.mul_pos hd2 ht1p
        omega
      else
        have ht2eq : t2 = d2 * v.x2 := by dsimp only [t2]; rw [hx3]; omega
        have ht2ne : t2 ≠ 0 := by
          intro h0
          rw [ht2eq] at h0
          rcases Int.mul_eq_zero.mp h0 with h | h
          · omega
          · exact hx2 h
        have ht2p : 0 < t2 * t2 := by
          rcases Int.lt_trichotomy t2 0 with hlt | heq | hgt
          · exact Int.mul_pos_of_neg_of_neg hlt hlt
          · exact absurd heq ht2ne
          · exact Int.mul_pos hgt hgt
        omega
    else
      have hx3p : 0 < v.x3 * v.x3 := by
        rcases Int.lt_trichotomy v.x3 0 with hlt | heq | hgt
        · exact Int.mul_pos_of_neg_of_neg hlt hlt
        · exact absurd heq hx3
        · exact Int.mul_pos hgt hgt
      have ht3p : 0 < d1 * d3 * (v.x3 * v.x3) := Int.mul_pos hcoeff3 hx3p
      omega
  have hd12 : 0 < d1 * d2 := Int.mul_pos hd1 hd2
  rcases Int.lt_trichotomy (symQuad3 m11 m12 m13 m22 m23 m33 v) 0 with hlt | heq | hgt
  · have hnp : d1 * d2 * symQuad3 m11 m12 m13 m22 m23 m33 v < 0 := Int.mul_neg_of_pos_of_neg hd12 hlt
    omega
  · rw [heq] at hpos_prod
    omega
  · exact hgt

/-- Family A_m = [[m, m, 1], [m-1, m, m], [m-2, m-1, m]] (Toeplitz). -/
def matAm (m : Int) : Mat3 :=
  ⟨m, m, 1, m - 1, m, m, m - 2, m - 1, m⟩

/-- Theorem 1(a): For EVERY integer m >= 3, A_m is strictly totally positive (all 19 minors > 0). -/
theorem Am_stp_all_ge3 (m : Int) (hm : 3 ≤ m) : IsSTP3 (matAm m) := by
  unfold IsSTP3 matAm det3
  simp only [det2]
  have hm_pos : 0 < m := by omega
  have hm1_pos : 0 < m - 1 := by omega
  have hm_m1 : 0 < m * (m - 1) := Int.mul_pos hm_pos hm1_pos
  have e_m_m : m * m - (m - 1) * m = m := by simp only [Int.sub_mul, Int.one_mul]; omega
  have e_m1_m : (m - 1) * (m - 1) - (m - 2) * m = 1 := by
    simp only [Int.sub_mul, Int.mul_sub, Int.one_mul]; omega
  have e_m_m2 : m * m - (m - 2) * m = 2 * m := by
    simp only [Int.sub_mul]; omega
  have e_m_m1_sq : m * (m - 1) - (m - 2) * m = m := by
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_one]; omega
  have e_22 : m * m - m * (m - 1) = m := by
    simp only [Int.mul_sub, Int.mul_one]; omega
  have e_12_13 : m * m - 1 * (m - 1) = m * (m - 1) + 1 := by
    simp only [Int.mul_sub, Int.mul_one, Int.one_mul]; omega
  have e_13_13 : m * m - 1 * (m - 2) = m * (m - 1) + 2 := by
    simp only [Int.mul_sub, Int.mul_one, Int.one_mul]; omega
  have e_23_13 : (m - 1) * m - m * (m - 2) = m := by
    simp only [Int.sub_mul, Int.mul_sub, Int.one_mul]; omega
  have e_13_12 : m * (m - 1) - m * (m - 2) = m := by
    simp only [Int.mul_sub, Int.mul_one]; omega
  have e_12_23 : m * m - 1 * m = m * (m - 1) := by
    simp only [Int.mul_sub, Int.mul_one, Int.one_mul]
  have e_det : m * (m * m - m * (m - 1)) - m * ((m - 1) * m - m * (m - 2)) +
      1 * ((m - 1) * (m - 1) - m * (m - 2)) = 1 := by
    rw [e_22, e_23_13]
    have e_t : (m - 1) * (m - 1) - m * (m - 2) = 1 := by
      rw [Int.mul_comm m (m - 2)]; exact e_m1_m
    rw [e_t]
    omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Int.mul_comm m (m - 1)]; omega
  · rw [e_12_13]; omega
  · rw [e_12_23]; exact hm_m1
  · rw [e_13_12]; omega
  · rw [e_13_13]; omega
  · rw [e_12_13]; omega
  · rw [Int.mul_comm m (m - 2), e_m1_m]; omega
  · rw [e_23_13]; omega
  · rw [e_22]; omega
  · rw [e_det]; omega

/-- Theorem 1(b): Minimal integer counterexample A_6 is STP and NOT diagonally stable. -/
def w1_A6 : Vec3 := ⟨-414, 500, -169⟩
def w2_A6 : Vec3 := ⟨126, 75, -88⟩

theorem A6_stp_and_not_ds (d1 d2 d3 : Int) (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) :
    IsSTP3 (matAm 6) ∧ ¬ (0 < lyapQuad (matAm 6) d1 d2 d3 w1_A6 ∧ 0 < lyapQuad (matAm 6) d1 d2 d3 w2_A6) := by
  refine ⟨Am_stp_all_ge3 6 (by omega), ?_⟩
  exact bbp_rank2_obstruction (matAm 6) w1_A6 w2_A6 (by decide) (by decide) (by decide) d1 d2 d3 hd1 hd2 hd3

/-- Theorem 1(c): Universal rank-2 certificate proving EVERY integer m >= 7 gives an STP Toeplitz matrix A_m that is NOT diagonally stable. -/
def w1_ge7 : Vec3 := ⟨-21, 29, -12⟩
def w2_ge7 : Vec3 := ⟨10, 4, -6⟩

theorem Am_not_ds_all_ge7 (m : Int) (hm : 7 ≤ m)
    (d1 d2 d3 : Int) (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) :
    IsSTP3 (matAm m) ∧ ¬ (0 < lyapQuad (matAm m) d1 d2 d3 w1_ge7 ∧ 0 < lyapQuad (matAm m) d1 d2 d3 w2_ge7) := by
  refine ⟨Am_stp_all_ge3 m (by omega), ?_⟩
  have h1 : diagAH1 (matAm m) w1_ge7 w2_ge7 < 0 := by
    simp only [diagAH1, matAm, w1_ge7, w2_ge7]
    omega
  have h2 : diagAH2 (matAm m) w1_ge7 w2_ge7 < 0 := by
    simp only [diagAH2, matAm, w1_ge7, w2_ge7]
    omega
  have h3 : diagAH3 (matAm m) w1_ge7 w2_ge7 < 0 := by
    simp only [diagAH3, matAm, w1_ge7, w2_ge7]
    omega
  exact bbp_rank2_obstruction (matAm m) w1_ge7 w2_ge7 h1 h2 h3 d1 d2 d3 hd1 hd2 hd3

/-- Theorem 1(d): Compact single-digit witness A_9 with 2-digit BBP certificate AND Kraaijevanger correlation certificate. -/
def w1_A9 : Vec3 := ⟨-11, 15, -6⟩
def w2_A9 : Vec3 := ⟨5, 2, -3⟩

theorem A9_not_ds_compact (d1 d2 d3 : Int) (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) :
    IsSTP3 (matAm 9) ∧ ¬ (0 < lyapQuad (matAm 9) d1 d2 d3 w1_A9 ∧ 0 < lyapQuad (matAm 9) d1 d2 d3 w2_A9) := by
  refine ⟨Am_stp_all_ge3 9 (by omega), ?_⟩
  exact bbp_rank2_obstruction (matAm 9) w1_A9 w2_A9 (by decide) (by decide) (by decide) d1 d2 d3 hd1 hd2 hd3

/-- Kraaijevanger (1991) scaled correlation matrix 20*S is SPD while det(A_9 o (20*S)) = -121248 < 0. -/
theorem A9_kraaijevanger_cert :
    let s11 : Int := 20
    let s12 : Int := -18
    let s13 : Int := 13
    let s22 : Int := 20
    let s23 : Int := -18
    let s33 : Int := 20
    0 < s11 ∧
    0 < s11 * s22 - s12 * s12 ∧
    0 < det3 ⟨s11, s12, s13, s12, s22, s23, s13, s23, s33⟩ ∧
    det3 ⟨9 * s11, 9 * s12, 1 * s13, 8 * s12, 9 * s22, 9 * s23, 7 * s13, 8 * s23, 9 * s33⟩ = -121248 := by
  decide

/-- Helper: general identity equating lyapQuad A d1 d2 d3 v with symQuad3. -/
private theorem lyapQuad_eq_symQuad3 (A : Mat3) (d1 d2 d3 : Int) (v : Vec3) :
    lyapQuad A d1 d2 d3 v =
    symQuad3 (2 * d1 * A.a11) (d1 * A.a12 + d2 * A.a21) (d1 * A.a13 + d3 * A.a31)
             (2 * d2 * A.a22) (d2 * A.a23 + d3 * A.a32) (2 * d3 * A.a33) v := by
  simp only [lyapQuad, symQuad3, Int.mul_add, Int.add_mul, Int.mul_assoc]
  have s1 : d1 * (v.x1 * (A.a11 * v.x1)) = d1 * (A.a11 * (v.x1 * v.x1)) := by
    rw [← Int.mul_assoc v.x1 A.a11, Int.mul_comm v.x1 A.a11, Int.mul_assoc]
  have s2 : d1 * (v.x1 * (A.a12 * v.x2)) = d1 * (A.a12 * (v.x1 * v.x2)) := by
    rw [← Int.mul_assoc v.x1 A.a12, Int.mul_comm v.x1 A.a12, Int.mul_assoc]
  have s3 : d1 * (v.x1 * (A.a13 * v.x3)) = d1 * (A.a13 * (v.x1 * v.x3)) := by
    rw [← Int.mul_assoc v.x1 A.a13, Int.mul_comm v.x1 A.a13, Int.mul_assoc]
  have s4 : d2 * (v.x2 * (A.a21 * v.x1)) = d2 * (A.a21 * (v.x1 * v.x2)) := by
    rw [← Int.mul_assoc v.x2 A.a21, Int.mul_comm v.x2 A.a21, Int.mul_assoc, Int.mul_comm v.x2 v.x1]
  have s5 : d2 * (v.x2 * (A.a22 * v.x2)) = d2 * (A.a22 * (v.x2 * v.x2)) := by
    rw [← Int.mul_assoc v.x2 A.a22, Int.mul_comm v.x2 A.a22, Int.mul_assoc]
  have s6 : d2 * (v.x2 * (A.a23 * v.x3)) = d2 * (A.a23 * (v.x2 * v.x3)) := by
    rw [← Int.mul_assoc v.x2 A.a23, Int.mul_comm v.x2 A.a23, Int.mul_assoc]
  have s7 : d3 * (v.x3 * (A.a31 * v.x1)) = d3 * (A.a31 * (v.x1 * v.x3)) := by
    rw [← Int.mul_assoc v.x3 A.a31, Int.mul_comm v.x3 A.a31, Int.mul_assoc, Int.mul_comm v.x3 v.x1]
  have s8 : d3 * (v.x3 * (A.a32 * v.x2)) = d3 * (A.a32 * (v.x2 * v.x3)) := by
    rw [← Int.mul_assoc v.x3 A.a32, Int.mul_comm v.x3 A.a32, Int.mul_assoc, Int.mul_comm v.x3 v.x2]
  have s9 : d3 * (v.x3 * (A.a33 * v.x3)) = d3 * (A.a33 * (v.x3 * v.x3)) := by
    rw [← Int.mul_assoc v.x3 A.a33, Int.mul_comm v.x3 A.a33, Int.mul_assoc]
  rw [s1, s2, s3, s4, s5, s6, s7, s8, s9]
  omega

/-- Theorem 1(e): Primal Sylvester certificates proving A_3, A_4, A_5 ARE diagonally stable. -/
theorem A3_diagonally_stable (v : Vec3) (hv : v.x1 ≠ 0 ∨ v.x2 ≠ 0 ∨ v.x3 ≠ 0) :
    0 < lyapQuad (matAm 3) 1 2 4 v := by
  rw [lyapQuad_eq_symQuad3]
  exact sylvester_3x3_pos_def 6 7 5 12 14 24 (by decide) (by decide) (by decide) v hv

theorem A4_diagonally_stable (v : Vec3) (hv : v.x1 ≠ 0 ∨ v.x2 ≠ 0 ∨ v.x3 ≠ 0) :
    0 < lyapQuad (matAm 4) 1 3 8 v := by
  rw [lyapQuad_eq_symQuad3]
  exact sylvester_3x3_pos_def 8 13 17 24 36 64 (by decide) (by decide) (by decide) v hv

theorem A5_diagonally_stable (v : Vec3) (hv : v.x1 ≠ 0 ∨ v.x2 ≠ 0 ∨ v.x3 ≠ 0) :
    0 < lyapQuad (matAm 5) 10 31 99 v := by
  rw [lyapQuad_eq_symQuad3]
  exact sylvester_3x3_pos_def 100 174 307 310 551 990 (by decide) (by decide) (by decide) v hv

/-- Theorem 2: Exact algebraic interval-disjointness proof for p >= 2*sqrt(2) - 2 (homogeneous over Z).
For any rational s = a/b > 0 with s^2 + 2s - 1 <= 0, we have t_- / s^2 >= t_+, i.e. (b - a)^2 * b^2 >= a^2 * (b + a)^2. -/
theorem thm2_interval_disjointness (a b : Int) (ha : 0 < a) (hb : 0 < b)
    (hle : a * a + 2 * a * b - b * b ≤ 0) :
    a * a * ((b + a) * (b + a)) ≤ (b - a) * (b - a) * (b * b) := by
  have hdiff : (b - a) * (b - a) * (b * b) - a * a * ((b + a) * (b + a)) =
      -(a * a + 2 * a * b - b * b) * (a * a + b * b) := by
    have eL : (b - a) * (b - a) * (b * b) = b * b * (b * b) - 2 * (a * (b * (b * b))) + a * a * (b * b) := by
      simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
      have c1 : a * (b * (b * b)) = b * (a * (b * b)) := by
        rw [← Int.mul_assoc a b, Int.mul_comm a b, Int.mul_assoc]
      rw [← c1]; omega
    have eR : a * a * ((b + a) * (b + a)) = a * a * (b * b) + 2 * (a * (a * (a * b))) + a * a * (a * a) := by
      simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]
      have c1 : a * (a * (b * a)) = a * (a * (a * b)) := by rw [Int.mul_comm b a]
      rw [c1]; omega
    have eF : -(a * a + 2 * a * b - b * b) * (a * a + b * b) =
        b * b * (b * b) - 2 * (a * (b * (b * b))) - 2 * (a * (a * (a * b))) - a * a * (a * a) := by
      have neg_eq : -(a * a + 2 * a * b - b * b) = b * b - a * a - 2 * (a * b) := by
        rw [Int.mul_assoc 2 a b]; omega
      rw [neg_eq]
      simp only [Int.sub_mul, Int.mul_add, Int.mul_assoc]
      have c1 : b * (b * (a * a)) = a * (a * (b * b)) := by
        rw [← Int.mul_assoc b a, Int.mul_comm b a, Int.mul_assoc, ← Int.mul_assoc b a, Int.mul_comm b a, Int.mul_assoc,
            ← Int.mul_assoc b a, Int.mul_comm b a, Int.mul_assoc]
      have c2 : a * (b * (a * a)) = a * (a * (a * b)) := by
        rw [Int.mul_comm b (a * a), Int.mul_assoc]
      rw [c1, c2]; omega
    rw [eL, eR, eF]; omega
  have ha2 : 0 < a * a := Int.mul_pos ha ha
  have hb2 : 0 < b * b := Int.mul_pos hb hb
  have hsum : 0 ≤ a * a + b * b := by omega
  have hpos : 0 ≤ -(a * a + 2 * a * b - b * b) := by omega
  have hprod : 0 ≤ -(a * a + 2 * a * b - b * b) * (a * a + b * b) := Int.mul_nonneg hpos hsum
  omega

/-- General two-parameter Theorem 2 interval disjointness: for s1 = a1/b1, s2 = a2/b2 in (0, 1),
if (1 + s1)(1 + s2) <= 2, i.e., (b1 + a1)*(b2 + a2) <= 2*b1*b2, then a2*(b1 + a1) <= (b1 - a1)*b2,
hence a2^2*(b1 + a1)^2 <= (b1 - a1)^2*b2^2, proving t_1- / s2^2 >= t_1+. -/
theorem thm2_two_param_disjointness (a1 b1 a2 b2 : Int)
    (ha1 : 0 < a1) (hb1 : a1 < b1) (ha2 : 0 < a2) (hb2 : a2 < b2)
    (hle : (b1 + a1) * (b2 + a2) ≤ 2 * (b1 * b2)) :
    (a2 * (b1 + a1)) * (a2 * (b1 + a1)) ≤ ((b1 - a1) * b2) * ((b1 - a1) * b2) := by
  have hlin : a2 * (b1 + a1) ≤ (b1 - a1) * b2 := by
    have h1 : (b1 + a1) * (b2 + a2) = b1 * b2 + b1 * a2 + a1 * b2 + a1 * a2 := by
      simp only [Int.add_mul, Int.mul_add]; omega
    have h2 : a2 * (b1 + a1) = b1 * a2 + a1 * a2 := by
      rw [Int.mul_add, Int.mul_comm a2 b1, Int.mul_comm a2 a1]
    have h3 : (b1 - a1) * b2 = b1 * b2 - a1 * b2 := Int.sub_mul b1 a1 b2
    omega
  have hposL : 0 ≤ a2 * (b1 + a1) := Int.mul_nonneg (by omega) (by omega)
  have hposR : 0 ≤ (b1 - a1) * b2 := Int.mul_nonneg (by omega) (by omega)
  exact Int.mul_le_mul hlin hlin hposL hposR

/-- Theorem 3: Scaled oscillatory Hessenberg matrix 49 * A_0(6/7) fails diagonal stability. -/
def matA0_67_scaled : Mat3 := ⟨49, 49, 0, 42, 49, 49, 36, 42, 49⟩
def w1_A0 : Vec3 := ⟨-41, 50, -17⟩
def w2_A0 : Vec3 := ⟨15, 9, -11⟩

theorem A0_67_not_ds (d1 d2 d3 : Int) (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) :
    ¬ (0 < lyapQuad matA0_67_scaled d1 d2 d3 w1_A0 ∧ 0 < lyapQuad matA0_67_scaled d1 d2 d3 w2_A0) :=
  bbp_rank2_obstruction matA0_67_scaled w1_A0 w2_A0 (by decide) (by decide) (by decide) d1 d2 d3 hd1 hd2 hd3

/-- Theorem 4(b): Cauchy matrix C_3 with x=(1,2,3), y=(1,20,21) scaled by lcm(2,3,4,21,22,23,24) = 42504. -/
def matC3_exact : Mat3 :=
  ⟨21252, 2024, 1932,
   14168, 1932, 1848,
   10626, 1848, 1771⟩

def w1_C3 : Vec3 := ⟨111, -10000, 9679⟩
def w2_C3 : Vec3 := ⟨-70, 734, 759⟩

theorem C3_stp_and_not_ds (d1 d2 d3 : Int) (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) :
    IsSTP3 matC3_exact ∧ ¬ (0 < lyapQuad matC3_exact d1 d2 d3 w1_C3 ∧ 0 < lyapQuad matC3_exact d1 d2 d3 w2_C3) := by
  refine ⟨by unfold IsSTP3 matC3_exact det3; simp only [det2]; decide, ?_⟩
  exact bbp_rank2_obstruction matC3_exact w1_C3 w2_C3 (by decide) (by decide) (by decide) d1 d2 d3 hd1 hd2 hd3

/-- Theorem 4(c): Vandermonde / Exponential-kernel matrix V(99, 100, 125) is STP and NOT diagonally stable. -/
def matV3 : Mat3 :=
  ⟨1, 99, 9801,
   1, 100, 10000,
   1, 125, 15625⟩

def w1_V3 : Vec3 := ⟨-3851100, 50000, -115⟩
def w2_V3 : Vec3 := ⟨-356400, -900, 82⟩

theorem V3_stp_and_not_ds (d1 d2 d3 : Int) (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) :
    IsSTP3 matV3 ∧ ¬ (0 < lyapQuad matV3 d1 d2 d3 w1_V3 ∧ 0 < lyapQuad matV3 d1 d2 d3 w2_V3) := by
  refine ⟨by unfold IsSTP3 matV3 det3; simp only [det2]; decide, ?_⟩
  exact bbp_rank2_obstruction matV3 w1_V3 w2_V3 (by decide) (by decide) (by decide) d1 d2 d3 hd1 hd2 hd3

/-- Theorem 5(b): Exact determinant identity for the symmetrized 3x3 matrix M = [[q, x, z], [x, q, y], [z, y, q]]
proving that if x^2 <= q^2/2, y^2 <= q^2/2, and 0 < q*z <= x*y/2, then all three leading principal minors of M are strictly positive. -/
theorem thm5b_scaled_det_identity (q x y z : Int) :
    det3 ⟨q, x, z, x, q, y, z, y, q⟩ = q * (q * q - x * x - y * y) + z * (2 * (x * y) - q * z) := by
  unfold det3 det2
  simp only [Int.mul_sub]
  have e1 : x * (x * q) = q * (x * x) := by rw [← Int.mul_assoc, Int.mul_comm (x * x) q]
  have e2 : x * (y * z) = z * (x * y) := by rw [← Int.mul_assoc, Int.mul_comm (x * y) z]
  have e3 : z * (2 * (x * y)) = 2 * (z * (x * y)) := by rw [← Int.mul_assoc z 2, Int.mul_comm z 2, Int.mul_assoc]
  rw [e1, e2, e3]
  omega

theorem thm5b_scaled_pos_minors (q x y z : Int)
    (hq : 0 < q) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxb : 2 * (x * x) ≤ q * q) (hyb : 2 * (y * y) ≤ q * q)
    (hzb : 2 * (q * z) ≤ x * y) :
    0 < q ∧
    0 < q * q - x * x ∧
    0 < det3 ⟨q, x, z, x, q, y, z, y, q⟩ := by
  have h1 : 0 < x * x := Int.mul_pos hx hx
  have h2 : 0 < y * y := Int.mul_pos hy hy
  have hxy : 0 < x * y := Int.mul_pos hx hy
  have hqxy : 0 ≤ q * q - x * x - y * y := by omega
  have hterm1 : 0 ≤ q * (q * q - x * x - y * y) := Int.mul_nonneg (Int.le_of_lt hq) hqxy
  have hmid : 0 < 2 * (x * y) - q * z := by omega
  have hterm2 : 0 < z * (2 * (x * y) - q * z) := Int.mul_pos hz hmid
  have hdet := thm5b_scaled_det_identity q x y z
  refine ⟨hq, by omega, by omega⟩

end BermanHershkowitz
