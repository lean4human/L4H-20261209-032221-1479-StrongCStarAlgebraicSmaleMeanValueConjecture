import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Data.List.OfFn

/-- Compute a product of at least two linear factors and its formal derivative. -/
def KrishnaStrongSmale.evalAndDeriv {A : Type*} [NonUnitalCommRing A] {n : ℕ}
    (a : Fin (n + 2) → A) (z : A) : A × A :=
  let x := z - a 0
  let y := z - a 1
  (List.ofFn fun i : Fin n => z - a i.succ.succ).foldl
    (fun pd t => (pd.1 * t, pd.2 * t + pd.1)) (x * y, x + y)

noncomputable def KrishnaStrongSmale.orderBound {A : Type*} [NonUnitalCommCStarAlgebra A]
    (d q : A) (c : ℝ) : Prop :=
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  d * star d ≤ ((c ^ 2 : ℝ) : ℂ) • (q * star q)

/-- Krishna's Conjecture 2.2, with both constants from equations (5) and (6). -/
def wishpool_target_prop : Prop :=
  ∀ (A : Type) [NonUnitalCommCStarAlgebra A] (n : ℕ)
    (a : Fin (n + 2) → A) (z : A),
    let p := KrishnaStrongSmale.evalAndDeriv a z
    p.2 ≠ 0 →
    ∃ w : A,
      let r := KrishnaStrongSmale.evalAndDeriv a w
      let d := p.1 - r.1
      let q := (z - w) * p.2
      r.2 = 0 ∧
        (KrishnaStrongSmale.orderBound d q 1 ∨
          KrishnaStrongSmale.orderBound d q (((n : ℝ) + 1) / ((n : ℝ) + 2)))
