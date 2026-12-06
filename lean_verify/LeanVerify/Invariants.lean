import LeanVerify.Transitions
namespace LeanVerify
def validatrx_lensSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= validatrx_lensMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
