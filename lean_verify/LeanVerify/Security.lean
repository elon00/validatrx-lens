import LeanVerify.Invariants
namespace LeanVerify
theorem validatrx_lens_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : validatrx_lensMint st amt val = none := by
  simp [validatrx_lensMint, hLock]

theorem validatrx_lens_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * validatrx_lensUnitCostWei) : validatrx_lensMint st amt val = none := by
  unfold validatrx_lensMint
  simp [Nat.not_le_of_lt hUnder]

theorem validatrx_lens_zero_owner_rejected (st : ContractState) :
    validatrx_lensAcceptOwner st 0 = none := by
  simp [validatrx_lensAcceptOwner]
end LeanVerify
