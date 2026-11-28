import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58203 :
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧
        ∀ i j : Fin 6,
          C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
            (270549416 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 17]⟩
    ], 18⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · have h : C.gates.all (fun g =>
        (match g.op with
         | PEqualNP.CircuitLowerBounds.GateOp.and => true
         | PEqualNP.CircuitLowerBounds.GateOp.or => true
         | PEqualNP.CircuitLowerBounds.GateOp.not => true
         | _ => false) &&
        decide (g.inputs.length ≤ 2)) = true := by
      decide +kernel
    intro g hg
    have hg' := (List.all_eq_true.mp h) g hg
    simp only [Bool.and_eq_true] at hg'
    constructor
    · cases hop : g.op <;> simp [hop] at hg' ⊢
    · exact of_decide_eq_true hg'.2
  · decide +kernel
  · decide +kernel