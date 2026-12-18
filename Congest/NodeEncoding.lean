import Congest.NodePhase
import Congest.Counters

/-!
Executable encodings for the actual fixed wire-token type and its bounded
keep metadata. The original numeric node identifiers are supplied input;
no graph enumeration is used to create a token identifier.
-/

namespace Congest.NodeEncoding

universe u
variable {Id : Type u}

def code (ids : Id ↪ ℕ) (r : ℕ) (token : NodePhase.Token Id r) : ℕ :=
  r*ids (NodePhase.origin token)+(NodePhase.trial token).val

theorem code_injective (ids : Id ↪ ℕ) (r : ℕ) (hr : 0 < r) :
    Function.Injective (code ids r) := by
  intro i j hij
  have ht := congrArg (fun x => x % r) hij
  have htrial : (NodePhase.trial i).val = (NodePhase.trial j).val := by
    simpa only [code,Nat.add_mod,Nat.mul_mod_right,zero_add,
      Nat.mod_eq_of_lt (NodePhase.trial i).isLt,Nat.mod_eq_of_lt (NodePhase.trial j).isLt] using ht
  have hid : ids (NodePhase.origin i) = ids (NodePhase.origin j) := by
    unfold code at hij
    rw [htrial] at hij
    exact Nat.mul_left_cancel hr (Nat.add_right_cancel hij)
  change ofLex i = ofLex j
  exact Prod.ext (ids.injective hid) (Fin.ext htrial)

theorem code_le (ids : Id ↪ ℕ) {n r exponent : ℕ} (hn : 1 ≤ n) (hrn : r ≤ n)
    (hid : ∀ v, ids v ≤ n^exponent) (token : NodePhase.Token Id r) :
    code ids r token ≤ 2*n^(exponent+1) := by
  have ht := (NodePhase.trial token).isLt
  have hm := Nat.mul_le_mul hrn (hid (NodePhase.origin token))
  have hp : 1 ≤ n^exponent := Nat.one_le_pow _ _ hn
  have hbase : n ≤ n*n^exponent := by nlinarith
  unfold code
  rw [pow_succ]
  nlinarith

def tokenBits (n exponent : ℕ) : ℕ := Wire.polynomialBits n 1 (exponent+1)
def fieldBits (n : ℕ) : ℕ := Wire.polynomialBits n 0 1
def tagBits (n exponent : ℕ) : ℕ := tokenBits n exponent+2*fieldBits n

def tokenEncoding (ids : Id ↪ ℕ) (n r exponent : ℕ) (hn : 1 ≤ n) (hr : 0 < r)
    (hrn : r ≤ n) (hid : ∀ v, ids v ≤ n^exponent) :
    NodePhase.Token Id r ↪ Fin (2^(tokenBits n exponent)) where
  toFun token := ⟨code ids r token,by
    apply (Nat.lt_succ_of_le (code_le ids hn hrn hid token)).trans_le
    exact Wire.polynomial_alphabet n 1 (exponent+1)⟩
  inj' := fun _ _ heq => code_injective ids r hr (congrArg Fin.val heq)

def fieldEncoding (n r : ℕ) (hrn : r ≤ n) : Fin (r+1) ↪ Fin (2^(fieldBits n)) := by
  have h : r+1 ≤ 2^(fieldBits n) := by
    apply (Nat.add_le_add_right hrn 1).trans
    simpa only [pow_zero,one_mul,pow_one] using Wire.polynomial_alphabet n 0 1
  exact Fin.castLEEmb h

def metadataEncoding (n r : ℕ) (hrn : r ≤ n) :
    NodePhase.Tag.{u} r ↪ Fin (2^(2*fieldBits n)) := by
  let field := fieldEncoding n r hrn
  let pair := field.prodMap field
  have he : 2^(fieldBits n)*2^(fieldBits n) = 2^(2*fieldBits n) := by
    rw [← pow_add]
    congr 1
    omega
  exact Equiv.ulift.toEmbedding.trans
    (pair.trans (finProdFinEquiv.trans (finCongr he)).toEmbedding)

def taggedEncoding (ids : Id ↪ ℕ) (n r exponent : ℕ) (hn : 1 ≤ n) (hr : 0 < r)
    (hrn : r ≤ n) (hid : ∀ v, ids v ≤ n^exponent) :
    (NodePhase.Token Id r × NodePhase.Tag r) ↪ Fin (2^(tagBits n exponent)) :=
  ((tokenEncoding ids n r exponent hn hr hrn hid).prodMap (metadataEncoding n r hrn)).trans
    (finProdFinEquiv.trans (finCongr (pow_add 2 (tokenBits n exponent) (2*fieldBits n)).symm)).toEmbedding

theorem token_bits_le {n : ℕ} (hn : 2 ≤ n) (exponent : ℕ) :
    tokenBits n exponent ≤ (exponent+3)*Nat.clog 2 n := by
  have h := Wire.polynomial_bits_le (b := 1) (d := exponent+1) hn
  simpa [tokenBits,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem field_bits_le {n : ℕ} (hn : 2 ≤ n) : fieldBits n ≤ 2*Nat.clog 2 n :=
  Wire.polynomial_bits_le hn

theorem tag_bits_le {n : ℕ} (hn : 2 ≤ n) (exponent : ℕ) :
    tagBits n exponent ≤ (exponent+7)*Nat.clog 2 n := by
  have ht := token_bits_le hn exponent
  have hf := field_bits_le hn
  unfold tagBits
  nlinarith

end Congest.NodeEncoding
