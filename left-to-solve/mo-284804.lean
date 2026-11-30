import OMAStatements.S_mo_284804

theorem OMA.solution : type_of% @OMA.S_mo_284804.main := by
  intro n δ hn h x c
  haveI : NeZero n := ⟨hn.ne'⟩
  refine ⟨((c - x) * (δ : ZMod n)⁻¹).val, ZMod.val_lt _, ?_⟩
  rw [ZMod.natCast_zmod_val, mul_assoc, mul_comm ((δ : ZMod n)⁻¹), ZMod.coe_mul_inv_eq_one δ h,
    mul_one]
  ring
