import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic

/-! A fixed, size-independent wire codec for the explicit startup machine. -/

namespace Congest.ConcreteBFS

structure Message where
  identifier : ℕ
  level : ℕ
  parent : ℕ
  count : ℕ
  maximum : ℕ
  n : ℕ
  radius : ℕ
  packets : ℕ
  degree : ℕ
  deriving DecidableEq

namespace Message

def zero : Message := ⟨0,0,0,0,0,0,0,0,0⟩

def encode (m : Message) : ℕ :=
  Nat.pair m.identifier (Nat.pair m.level (Nat.pair m.parent
    (Nat.pair m.count (Nat.pair m.maximum (Nat.pair m.n
      (Nat.pair m.radius (Nat.pair m.packets m.degree)))))))

def decode (word : ℕ) : Message :=
  let p0 := Nat.unpair word
  let p1 := Nat.unpair p0.2
  let p2 := Nat.unpair p1.2
  let p3 := Nat.unpair p2.2
  let p4 := Nat.unpair p3.2
  let p5 := Nat.unpair p4.2
  let p6 := Nat.unpair p5.2
  let p7 := Nat.unpair p6.2
  ⟨p0.1,p1.1,p2.1,p3.1,p4.1,p5.1,p6.1,p7.1,p7.2⟩

@[simp] theorem decode_encode (m : Message) : decode (encode m) = m := by
  cases m
  simp [encode,decode,Nat.unpair_pair]

def fromWire (word : Option ℕ) : Message := word.map decode |>.getD zero

@[simp] theorem fromWire_some (m : Message) : fromWire (some m.encode) = m := by
  simp [fromWire]

end Message


theorem pair_le_quadratic {x y bound : ℕ} (hx : x ≤ bound) (hy : y ≤ bound) :
    Nat.pair x y ≤ bound^2 + 2*bound := by
  have hxx : x*x ≤ bound*bound := Nat.mul_le_mul hx hx
  have hyy : y*y ≤ bound*bound := Nat.mul_le_mul hy hy
  unfold Nat.pair
  split <;> nlinarith

theorem pair_power_extend {x y bound power : ℕ} (hbound : 2 ≤ bound)
    (hpower : 1 ≤ power) (hx : x ≤ bound) (hy : y ≤ bound^power) :
    Nat.pair x y ≤ bound^(2*power+2) := by
  have hb : bound ≤ bound^power := by
    calc
      bound = bound^1 := by simp
      _ ≤ bound^power := Nat.pow_le_pow_right (by omega) hpower
  have hB : 1 ≤ bound^power := by omega
  have hpair := pair_le_quadratic (hx.trans hb) hy
  have hsquare : 4 ≤ bound^2 := by nlinarith
  calc
    Nat.pair x y ≤ 4*(bound^power)^2 := by nlinarith
    _ ≤ bound^2*(bound^power)^2 := Nat.mul_le_mul_right _ hsquare
    _ = bound^(2*power+2) := by
      rw [← pow_mul,← pow_add]
      congr 1
      omega

namespace Message

def Bounded (m : Message) (bound : ℕ) : Prop :=
  m.identifier ≤ bound ∧ m.level ≤ bound ∧ m.parent ≤ bound ∧
  m.count ≤ bound ∧ m.maximum ≤ bound ∧ m.n ≤ bound ∧
  m.radius ≤ bound ∧ m.packets ≤ bound ∧ m.degree ≤ bound

theorem encode_bound (m : Message) (bound : ℕ) (hbound : 2 ≤ bound)
    (h : m.Bounded bound) : m.encode ≤ bound^766 := by
  obtain ⟨hi,hl,hp,hc,hm,hn,hr,hk,hd⟩ := h
  have h7 : Nat.pair m.packets m.degree ≤ bound^4 := by
    simpa using pair_power_extend hbound (by decide : 1 ≤ 1) hk (by simpa using hd)
  have h6 : Nat.pair m.radius (Nat.pair m.packets m.degree) ≤ bound^10 := by
    simpa using pair_power_extend hbound (by decide : 1 ≤ 4) hr h7
  have h5 : Nat.pair m.n (Nat.pair m.radius (Nat.pair m.packets m.degree)) ≤ bound^22 := by
    simpa using pair_power_extend hbound (by decide : 1 ≤ 10) hn h6
  have h4 : Nat.pair m.maximum (Nat.pair m.n (Nat.pair m.radius (Nat.pair m.packets m.degree))) ≤ bound^46 := by
    simpa using pair_power_extend hbound (by decide : 1 ≤ 22) hm h5
  have h3 : Nat.pair m.count (Nat.pair m.maximum (Nat.pair m.n
      (Nat.pair m.radius (Nat.pair m.packets m.degree)))) ≤ bound^94 := by
    simpa using pair_power_extend hbound (by decide : 1 ≤ 46) hc h4
  have h2 : Nat.pair m.parent (Nat.pair m.count (Nat.pair m.maximum (Nat.pair m.n
      (Nat.pair m.radius (Nat.pair m.packets m.degree))))) ≤ bound^190 := by
    simpa using pair_power_extend hbound (by decide : 1 ≤ 94) hp h3
  have h1 : Nat.pair m.level (Nat.pair m.parent (Nat.pair m.count (Nat.pair m.maximum (Nat.pair m.n
      (Nat.pair m.radius (Nat.pair m.packets m.degree)))))) ≤ bound^382 := by
    simpa using pair_power_extend hbound (by decide : 1 ≤ 190) hl h2
  simpa only [encode,show 2*382+2=766 from rfl] using
    pair_power_extend hbound (by decide : 1 ≤ 382) hi h1

theorem encode_lt (m : Message) (bits : ℕ) (hbits : 0 < bits)
    (h : m.Bounded (2^bits)) : m.encode < 2^(1024*bits) := by
  have hb : 2 ≤ 2^bits := by
    calc
      2 = 2^1 := by norm_num
      _ ≤ 2^bits := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    m.encode ≤ (2^bits)^766 := m.encode_bound _ hb h
    _ = 2^(766*bits) := by rw [← pow_mul]; congr 1; omega
    _ < 2^(1024*bits) := Nat.pow_lt_pow_right (by decide) (by omega)

end Message

end Congest.ConcreteBFS
