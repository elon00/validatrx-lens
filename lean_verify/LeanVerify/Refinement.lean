import LeanVerify.Correctness
namespace LeanVerify
def validatrx_lensInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (validatrx_lensMint validatrx_lensInit 2 (2 * validatrx_lensUnitCostWei)).isSome = true := by decide
example : validatrx_lensMint { validatrx_lensInit with locked := 2 } 1 validatrx_lensUnitCostWei = none := by decide
example : validatrx_lensAcceptOwner validatrx_lensInit 0 = none := by decide
end LeanVerify
