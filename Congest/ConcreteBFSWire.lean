import Congest.ConcreteBFSMetadata

/-! A concrete logarithmic bound for every word emitted by startup. -/
namespace Congest.ConcreteBFS

open Bootstrap NetworkProgram NetworkProgram.Program
noncomputable section
universe u

namespace Message

theorem bounded_mono {m : Message} {a b : ℕ} (hm : m.Bounded a) (hab : a ≤ b) :
    m.Bounded b := by
  rcases hm with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  exact ⟨h1.trans hab,h2.trans hab,h3.trans hab,h4.trans hab,h5.trans hab,
    h6.trans hab,h7.trans hab,h8.trans hab,h9.trans hab⟩

end Message

variable {Id : Type u} [Fintype Id] [LinearOrder Id]
variable (G : SimpleGraph Id) [DecidableRel G.Adj] (hG : G.Connected)
variable {bits k : ℕ} (ids : Id ↪ ℕ) (source : Id) (payload : Fin k → Packet bits)

include hG

theorem outgoing_bound (e b : ℕ) (hn : 2 ≤ Fintype.card Id)
    (hids : ∀ v, ids v ≤ (Fintype.card Id)^e)
    (hk : k ≤ (Fintype.card Id)^b) (time : ℕ) (v : Id) (p : Fin (rawView G v).ports) :
    (outgoing ids (rawView G v) (state G ids source payload time v) p).Bounded
      ((Fintype.card Id)^(1+e+b)) := by
  let bound := (Fintype.card Id)^(1+e+b)
  have hn1 : 1 ≤ Fintype.card Id := by omega
  have hnB : Fintype.card Id ≤ bound := by
    calc Fintype.card Id = (Fintype.card Id)^1 := by simp
         _ ≤ bound := Nat.pow_le_pow_right hn1 (by omega)
  have heB : (Fintype.card Id)^e ≤ bound := Nat.pow_le_pow_right hn1 (by omega)
  have hbB : (Fintype.card Id)^b ≤ bound := Nat.pow_le_pow_right hn1 (by omega)
  have hrB : GraphData.radius G source ≤ bound :=
    (GraphData.radius_bound G hG source).trans ((Nat.sub_le _ _).trans hnB)
  have hdB : (canonicalShared G source k).degree ≤ bound := by
    rw [← rawView_ports G source k]
    exact (Finset.card_le_univ (view G source).neighbors).trans hnB
  have hm : (state G ids source payload time v).metadata.n ≤ bound ∧
      (state G ids source payload time v).metadata.R ≤ bound ∧
      (state G ids source payload time v).metadata.k ≤ bound ∧
      (state G ids source payload time v).metadata.degree ≤ bound := by
    rcases metadata_cases G hG ids source payload time v with hz | hc
    · rw [hz]
      exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
    · rw [hc]
      exact ⟨hnB,hrB,hk.trans hbB,hdB⟩
  change ids v ≤ bound ∧ (state G ids source payload time v).level ≤ bound ∧
    (if (state G ids source payload time v).parent = some p then 1 else 0) ≤ bound ∧
    (state G ids source payload time v).count ≤ bound ∧
    (state G ids source payload time v).maximum ≤ bound ∧
    (state G ids source payload time v).metadata.n ≤ bound ∧
    (state G ids source payload time v).metadata.R ≤ bound ∧
    (state G ids source payload time v).metadata.k ≤ bound ∧
    (state G ids source payload time v).metadata.degree ≤ bound
  refine ⟨(hids v).trans heB,(level_bound G hG ids source payload time v).trans hnB,?_,
    (count_bound G hG ids source payload time v).trans hnB,
    (maximum_bound G hG ids source payload time v).trans hrB,hm⟩
  split_ifs <;> omega

theorem outgoing_word_bound (e b : ℕ) (hn : 2 ≤ Fintype.card Id)
    (hids : ∀ v, ids v ≤ (Fintype.card Id)^e)
    (hk : k ≤ (Fintype.card Id)^b) (time : ℕ) (v : Id) (p : Fin (rawView G v).ports) :
    (outgoing ids (rawView G v) (state G ids source payload time v) p).encode <
      2^(1024*(1+e+b)*Nat.clog 2 (Fintype.card Id)) := by
  have hc : 0 < (1+e+b)*Nat.clog 2 (Fintype.card Id) :=
    Nat.mul_pos (by omega) (Nat.clog_pos (by decide) hn)
  have hp : (Fintype.card Id)^(1+e+b) ≤
      2^((1+e+b)*Nat.clog 2 (Fintype.card Id)) := by
    have hh := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card Id)) (1+e+b)
    rwa [← pow_mul,Nat.mul_comm (Nat.clog 2 (Fintype.card Id))] at hh
  have hm := Message.bounded_mono (outgoing_bound G hG ids source payload e b hn hids hk time v p) hp
  simpa only [Nat.mul_assoc] using Message.encode_lt _ _ hc hm

end
end Congest.ConcreteBFS
