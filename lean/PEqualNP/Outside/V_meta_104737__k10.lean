import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_104737__k10_aux
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 128
def zero : Sig := 0
def one : Sig := BitVec.allOnes 128
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]

def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)

private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega

def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩

def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]

def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero

def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w

def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)

private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]

private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]

private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)

def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b

private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩

theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]

def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)

private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega

private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl

private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _

private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]

abbrev Wire (R : Type) := R → Bool

def inv {R} (a : Wire R) : Wire R := fun r => !(a r)

def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b

def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b

noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0

noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum

def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)

def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a

def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)

def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs

def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))

theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]

theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]

theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩

theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,if_pos h,if_pos (this.mpr h)]
  · simp only [cost,if_neg h,if_neg (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩

theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)

theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))

theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy

theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]

theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega

def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)

theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]

theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih

theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega

abbrev Row := Fin 128
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)

theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]

theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩

theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r

theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _

theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl

theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl

theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]

theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]

theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)

theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]

theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl

theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)

theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩

def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs

theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩

theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))

def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) :
    bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) :
    observe (rename f a) = restrictRows f (observe a) := by funext r; exact bit_rename f a r
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) :
    rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext
  intro r
  simp only [bit_rename,bit_bin]

theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) :
    Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩ := onto ⟨j,hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [bit_rename,bit_rename,hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz,fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)),fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
      exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih

theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩

def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
theorem reach_up {R u} {roots : List (Wire R)} {p bank} (h : Reach false roots p bank) : Reach u roots p bank := by
  have up {bank : List (Wire R)} {a} (h : Available false bank a) : Available u bank a :=
    h.imp id (Or.imp id (fun h => Bool.noConfusion h.1))
  induction h using Reach.ind with
  | start => exact Reach.start
  | two op h ha hb ih => exact Reach.two op ih (up ha) (up hb)
theorem lower_down {u roots T L} (h : Lower true roots T L) : Lower u roots T L := by
  cases u
  · exact fun p bank hr ha => h p bank (reach_up hr) (ha.imp id (Or.imp id (fun h => Bool.noConfusion h.1)))
  · exact h

def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S

def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v

theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)

theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv

theorem mass_append {R} (a b : List (Wire R)) : mass (a++b) = mass a + mass b := by
  simp [mass]
theorem mass_constants {R} (xs : List (Wire R)) (hc : ∀ x ∈ xs, Constant x) :
    mass xs = xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [mass_cons,List.length_cons,cost,if_pos ha,ih (fun x hx => hc x (by simp [hx]))]
    omega

theorem lower_slice {u} {roots other : List Sig} {T G : Sig} (pT : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true) (pG : proper G)
    (r : Row → Row) (eq : rename r T = G)
    (covered : ∀ a ∈ roots, Available u (other.map observe) (observe (rename r a)))
    (singles : Finset Sig) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (observe (rename r a)))
    (L : Nat) (prior : Lower u other G L) : Lower u roots T (L + singles.card) := by
  classical
  intro p bank hh ha
  obtain ⟨k,S,hk,run,sub⟩ := reach_live pT nT nR hh ha
  have subS : singles ⊆ S := by
    intro a hs
    obtain ⟨i,j,hd,hiso⟩ := necessary a hs
    exact raw_required run roots a sub i j hd hiso
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front,List.nodup_append]
    refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro a ha b hb he
    subst b
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset=S := by ext a; simp [front,Finset.union_sdiff_of_subset subS]
  have run' := list_run run front nd fe
  have gc : restrictRows r (observe T) = observe G := (observe_rename _ _).symm.trans (congrArg observe eq)
  have supp : supply u (other.map observe) ((front.map observe).map (restrictRows r)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
    rw [←observe_rename]
    exact covered a (sub _ (fe ▸ List.mem_toFinset.mpr hmem))
  have bound := projected_bound r run' (gc ▸ observe_proper pG) Reach.start supp
    (L:=L) (gc ▸ prior)
  have massLo : singles.card ≤ mass ((front.map observe).map (restrictRows r)) := by
    simp only [front,List.map_append,mass_append]
    let xs := (singles.toList.map observe).map (restrictRows r)
    have only : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
      rw [←observe_rename]
      exact constant _ (Finset.mem_toList.mp hmem)
    have sz := mass_constants xs only
    simp only [xs,List.length_map,Finset.length_toList] at sz
    change singles.card ≤ mass xs + _
    rw [sz]
    omega
  omega

def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))

theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]

theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)

def Sep (T : Sig) (width : Nat) (pos negRow : Fin width → Row)
    (asig : Sig → BitVec width × BitVec width) : Prop :=
  (∀ i, bit (pos i) T = true ∧ bit (negRow i) T = false) ∧
  ∀ w i, (asig w).1.getLsbD i.val = bit (pos i) w ∧
    (asig w).2.getLsbD i.val = bit (negRow i) w

def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2

def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws

theorem covered_bit {n : Nat} {oriented : Bool} {sig : Sig → BitVec n × BitVec n} {ws : List Sig} {i : Fin n} :
    (covered oriented sig ws).getLsbD i.val = true ↔
    ∃ a ∈ ws, (column oriented (sig a)).getLsbD i.val = true := by
  induction ws with
  | nil => simp [covered]
  | cons a ws ih =>
    simp only [covered,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp]

theorem cover_sound {u T k S} (h : Live u T k S) {ws : List Sig} (he : ws.toFinset=S)
    {width : Nat} {r s : Fin width → Row} {sig} (correct : Sep T width r s sig)
    (oriented : Bool) (zeroNot : oriented=true → u=false) :
    covered oriented sig ws = BitVec.allOnes width := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin width := ⟨j,hj⟩
  have yes := (correct.1 i).1
  have no := (correct.1 i).2
  rw [BitVec.getLsbD_allOnes]; simp only [hj,decide_true]
  apply (covered_bit (i:=i)).mpr
  cases oriented with
  | false =>
    obtain ⟨a,ha,hd⟩ := live_row_difference h (show bit (r i) T ≠ bit (s i) T by simp [yes,no])
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,Bool.false_eq_true,ite_false,BitVec.getLsbD_xor,(correct.2 a i).1,(correct.2 a i).2]
    cases hx : bit (r i) a <;> cases hy : bit (s i) a <;> simp_all
  | true =>
    obtain ⟨a,ha,hp,hn⟩ := mono_row_difference h (zeroNot rfl) yes no
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,ite_true,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,
      Bool.true_and,(correct.2 a i).1,(correct.2 a i).2,hp,hn,Bool.not_false,Bool.and_self]

theorem cover_required {u T ws k} (h : Live u T k (List.toFinset ws)) {n : Nat} {r s : Fin n → Row} {sig}
    (correct : Sep T n r s sig) :
    covered (!u) sig ws = BitVec.allOnes n := by
  apply cover_sound h rfl correct
  simp

def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p

def masked (d a : Sig) := a &&& d
def availableB (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) :=
  let m := masked d a
  m == zero || m == d || (pool.map (masked d)).any (fun v => v==m) ||
    (u && (let c := masked d (neg a); (pool.map (masked d)).any (fun v => v==c)))

theorem masked_eq {f : Row → Row} {d a b : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = masked d b) :
    restrictRows f (observe a) = restrictRows f (observe b) := by
  funext r
  have h := congrArg (bit (f r)) eq
  change bit (f r) a = bit (f r) b
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using h

theorem masked_zero {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = zero) : restrictRows f (observe a) = fun _ => false := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = false
  rw [bit_zero] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

theorem masked_one {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = d) : restrictRows f (observe a) = fun _ => true := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = true
  rw [dom r] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

def poolSupply (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (pool : List Sig) :=
  ∀ a ∈ pool, Available u bank (restrictRows f (observe a))

theorem availableB_sound {u} {f : Row → Row} {d a : Sig} {bank pool}
    (dom : ∀ r, bit (f r) d = true) (supplyB : poolSupply u f bank pool)
    (check : availableB u d pool a = true) : Available u bank (restrictRows f (observe a)) := by
  simp only [availableB,List.any_map,Function.comp_def,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at check
  rcases check with ((hz | ho) | ⟨v,hv,he⟩) | ⟨hu,v,hv,he⟩
  · exact Or.inr (Or.inl ⟨false,masked_zero dom hz⟩)
  · exact Or.inr (Or.inl ⟨true,masked_one dom ho⟩)
  · exact masked_eq dom he ▸ supplyB v hv
  · have h := avail_inv hu (masked_eq dom he ▸ supplyB v hv)
    rw [obs_neg] at h
    have e : inv (restrictRows f (inv (observe a))) = restrictRows f (observe a) := by
      funext r
      simp [inv,restrictRows]
    rwa [e] at h

def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := 0xffffffffffffffffffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000
  | _ => 0xffffffffffffffff0000000000000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,if_neg h0,if_neg h1,if_neg h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (o : Nat) : ∃ e, e < 4 ∧ ∀ a b, bin o a b = bin e a b := by
  by_cases h : o < 4
  · exact ⟨o,h,fun _ _ => rfl⟩
  · refine ⟨3,by omega,fun a b => ?_⟩
    have h0 : o ≠ 0 := by omega
    have h1 : o ≠ 1 := by omega
    have h2 : o ≠ 2 := by omega
    simp [bin,h0,h1,h2]
theorem W_zero : W 0 = zero := rfl
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this

def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (R : List Nat) (T L : Nat) : Prop := Lower true (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice true (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R

def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))

structure BaseP (T : Nat) (R : List Nat) : Prop where
  lt : T < 2^128
  plain : plainWord (W T) = true
  nodup : (rootsW R).Nodup
  plainR : (rootsW R).all plainWord = true
  ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a
  prop : proper (W T)

theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl

theorem lowOf {T R E K} (hB : baseOK T R E = true) (h : Impossible true (W T) K (rootsW R).toFinset) :
    LowN R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega

def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))

theorem mkSlice {R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL

def av (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || Nat.beq x (Nat.xor d m))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool (P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)]) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d

abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available true bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,if_pos c]
    exact Nat.le_refl 1
theorem av_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS f bank P)
    (h : av d P v = true) : Available true bank (RF f v) := by
  simp only [av,Bool.or_eq_true,List.any_eq_true] at h
  rw [←rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | h⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]
    exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
    exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [←Nat.eq_of_beq_eq_true h]
    exact hP x hx
  · have e := hP x hx
    rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e' := avail_inv rfl e
    rwa [inv_inv'] at e'
theorem rf_nb (f : Row → Row) (o a b : Nat) : RF f (nb o a b) = comb o (RF f a) (RF f b) := by
  unfold RF
  rw [W_nb,obs_bin,restrict_comb]
theorem pay_nb {f : Row → Row} {roots bank p P} (o a b : Nat) (hr : Reach true roots p bank) (hP : PS f bank P)
    (ha : Available true bank (RF f a)) (hb : Available true bank (RF f b)) :
    ∃ next, Reach true roots (p+1) next ∧ PS f next P ∧ Available true next (RF f (nb o a b)) ∧
      ∀ v, Available true bank v → Available true next v := by
  obtain ⟨e,he,heq⟩ := bin_four o
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) (Or.inr ⟨rfl,he⟩) ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {f : Row → Row} {bank P} (hP : PS f bank P) (i : Nat) : Available true bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach true roots p bank)
    (hP : PS f bank P) : ∃ next, Reach true roots (p+cs.length) next ∧ PS f next (mkPool P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
    have : PS f next (P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)]) := by
      intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact h2 v hv
      · rw [List.mem_singleton.mp hv]
        exact h3
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩

abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  rest.all (av c.1 c.2.2.2) && keepB c.1 c.2.2.2 ka a && keepB c.1 c.2.2.2 kb b &&
  (bif av c.1 c.2.2.2 z then
    Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b))))
  else av c.1 c.2.2.2 a && av c.1 c.2.2.2 b &&
    Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b)))))
def sepEval (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  let e := fun v => (Nat.testBit v p.1 == Nat.testBit v p.2)
  e z && (!ka || e a) && (!kb || e b) && rest.all e
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && (T.testBit p.1 != T.testBit p.2)

def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,if_pos rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]

def CutP (R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach true (roots.map observe) c.2.2.1 bank ∧ PS f bank c.2.2.2 ∧
    ∀ p bank, Reach true (roots.map observe) p bank → Available true bank (restrictRows f (observe (W T))) → c.2.1 ≤ p

theorem cut_sound {R T c k rest a b o ka kb} (hc : CutP R T c)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval k rest a b (nb o a b) ka kb c = true) :
    Impossible true (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have key : ∃ q bank', Reach true (roots.map observe) q bank' ∧ PS f bank' c.2.2.2 ∧ Available true bank' (RF f (nb o a b)) ∧
      k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
    cases hz : av c.1 c.2.2.2 (nb o a b)
    · rw [hz,cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at h4
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b hr hP (av_ok dom hP h4.1.1) (av_ok dom hP h4.1.2)
      refine ⟨_,next,n1,n2,n3,?_⟩
      have := h4.2
      exact this
    · rw [hz,cond_true,Nat.blt_eq] at h4
      exact ⟨_,bank,hr,hP,av_ok dom hP hz,h4⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply true bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available true bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  omega

theorem sep_sound {T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval rest a b (nb o a b) ka kb p = true) :
    Impossible true (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,bne_iff_ne] at hT
  obtain ⟨⟨p1,p2⟩,hd⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  intro k' _ run
  obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W]; exact hd)
  apply hne
  rw [List.mem_toFinset] at hv
  rcases List.mem_cons.mp hv with rfl | hv
  · rw [bit_W,bit_W]; exact h1
  rcases mem_kept hv with rfl | hv'
  · cases ka
    · cases kb
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        rw [←e,bit_W,bit_W]; exact h4 x hx
      · rcases List.mem_cons.mp hv with e | hv
        · rw [e,bit_W,bit_W]; exact h3.resolve_left (by simp)
        · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
          rw [←e,bit_W,bit_W]; exact h4 x hx
    · rw [bit_W,bit_W]; exact h2.resolve_left (by simp)
  · cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv'
      rw [←e,bit_W,bit_W]; exact h4 x hx
    · rcases List.mem_cons.mp hv' with e | hv
      · rw [e,bit_W,bit_W]; exact h3.resolve_left (by simp)
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        rw [←e,bit_W,bit_W]; exact h4 x hx

abbrev StD := List Nat × List Nat × List Nat × List (List Nat)
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))

def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop

def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def mkCut (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool (initPool s.1 s.2.2) c.2)
def hintOK (k : Nat) (cuts : List CutV) (seps : List (Nat × Nat)) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i 100 then (match cuts[i]? with
    | some c => cutEval k rest a b z ka kb c
    | none => false)
  else (match seps[i-100]? with
    | some q => sepEval rest a b z ka kb q
    | none => false)
def kidOK (k : Nat) (next : List (List Nat)) (cuts : List CutV) (seps : List (Nat × Nat)) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK k cuts seps rest a b z kk.1 kk.2) ||
  next.any (beqL (kidN rest a b z kk.1 kk.2))
def pairOK (k : Nat) (next : List (List Nat)) (cuts : List CutV) (seps : List (Nat × Nat)) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  [0,1,2,3].all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK k next cuts seps p.2.2 hints p.1 p.2.1 z)
def allZip (f : Nat × Nat × List Nat → List Nat → Bool) : List (Nat × Nat × List Nat) → List (List Nat) → Bool
  | [],_ => true
  | p::ps,[] => f p [] && allZip f ps []
  | p::ps,h::hs => f p h && allZip f ps hs
theorem allZip_ok {f ps hs} (h : allZip f ps hs = true) : ∀ p ∈ ps, ∃ x, f p x = true := by
  induction ps generalizing hs with
  | nil => intro p hp; cases hp
  | cons q ps ih =>
    intro p hp
    cases hs with
    | nil =>
      simp only [allZip,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_,h.1⟩
      · exact ih h.2 p hp
    | cons x hs =>
      simp only [allZip,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_,h.1⟩
      · exact ih h.2 p hp
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^128)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^128 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOK (T : Nat) (K : List CutV) (P : List (Nat × Nat)) (k : Nat) (next : List (List Nat)) (st : StD) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  allZip (pairOK k next (st.2.1.filterMap fun i => K[i]?) (st.2.2.1.filterMap fun i => P[i]?) st.1) (pairs st.1) st.2.2.2
def levelOK (T : Nat) (K : List CutV) (P : List (Nat × Nat)) (k : Nat) (next : List (List Nat)) (D : List StD) : Bool :=
  D.all (stOK T K P k next)
def LevelN (R : List Nat) (T k : Nat) (D : List StD) : Prop :=
  ∀ st ∈ D, Impossible true (W T) k (st.1.map W).toFinset
theorem cutsGood {R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceN R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut Z), CutP R T c := by
  intro c hc
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=true) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1

theorem stStep {R T E K P k next st} (hB : baseOK T R E = true) (hK : ∀ c ∈ K, CutP R T c) (hP : P.all (sepOK T) = true)
    (hn : ∀ s ∈ next, Impossible true (W T) k (s.map W).toFinset)
    (h : stOK T K P k next st = true) : Impossible true (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  have good : ∀ c ∈ st.2.1.filterMap (fun i => K[i]?), CutP R T c := by
    intro c hc
    obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp hc
    exact hK c (List.mem_of_getElem? hi)
  have hs : ∀ q ∈ st.2.2.1.filterMap (fun i => P[i]?), sepOK T q = true := by
    intro q hq
    obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp hq
    exact List.all_eq_true.mp hP q (List.mem_of_getElem? hi)
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have hd4 : d < 4 := by
    rcases hd with h | ⟨_,h⟩ <;> omega
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  obtain ⟨x,hx⟩ := allZip_ok hz p hp

  have core : ∀ (o : Nat) (ja jb : Bool), o < 4 → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible true (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (by
      have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by omega
      simpa using this)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,if_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with (hk | hk) | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      cases hb : Nat.blt i 100
      · rw [hb,cond_false] at hi
        cases hg : (st.2.2.1.filterMap (fun i => P[i]?))[i-100]? with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some q =>
          rw [hg] at hi
          exact sep_sound (hs q (List.mem_of_getElem? hg)) hi
      · rw [hb,cond_true] at hi
        cases hg : (st.2.1.filterMap (fun i => K[i]?))[i]? with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some q =>
          rw [hg] at hi
          exact cut_sound (good q (List.mem_of_getElem? hg)) nk hi
    · obtain ⟨s,hs',e⟩ := List.any_eq_true.mp hk
      rw [←kid_fin]
      rw [beqL_ok e]
      exact hn s hs'
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd4 (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have f4 : flipOp d < 4 := by
      rcases hfl.1 with h | ⟨_,h⟩ <;> omega
    have r := core (flipOp d) kb ka f4 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r

theorem levelStep {R T E K P k D' D} (hB : baseOK T R E = true) (hK : ∀ c ∈ K, CutP R T c) (hP : P.all (sepOK T) = true)
    (hI : LevelN R T k D') (h : levelOK T K P k (D'.map Prod.fst) D = true) : LevelN R T (k+1) D := by
  intro st hst
  refine stStep hB hK hP ?_ (List.all_eq_true.mp h st hst)
  intro s hs
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
  exact hI q hq
theorem chunks {T : Nat} {K : List CutV} {P : List (Nat × Nat)} {k : Nat} {next : List (List Nat)} (c : Nat) (D : List StD) (n : Nat) (hc : 0 < c)
    (hl : Nat.ble D.length (n*c) = true)
    (h : ∀ i, i < n → levelOK T K P k next ((D.drop (i*c)).take c) = true) : levelOK T K P k next D = true := by
  rw [levelOK,List.all_eq_true]
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
  have hl' := Nat.le_of_ble_eq_true hl
  have hi : j / c < n := by
    rw [Nat.div_lt_iff_lt_mul hc]
    omega
  refine List.all_eq_true.mp (h _ hi) _ ?_
  have hm : j / c * c + j % c = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j c
  have hmod := Nat.mod_lt j hc
  refine List.mem_of_getElem? (i := j % c) ?_
  rw [List.getElem?_take_of_lt hmod,List.getElem?_drop,hm]
  exact List.getElem?_eq_getElem hj
theorem lowSearch {R T E K D} (hB : baseOK T R E = true) (hI : LevelN R T K D)
    (h : (D.map Prod.fst).contains (R.map xN) = true) : LowN R T (K+1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨q,hq,e⟩ := List.mem_map.mp h
  have := hI q hq
  rw [e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this

def target (x : Fin 7 → Bool) : Bool := (340281327522013731123610191537322885120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def wit : Circuit := ⟨[⟨GateOp.and, [0, 1]⟩, ⟨GateOp.and, [7, 2]⟩, ⟨GateOp.or, [8, 5]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.and, [4, 6]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.and, [13, 9]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.and, [10, 15]⟩], 16⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def decNat (b : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | f+1, n, acc => bif Nat.beq n 0 then acc.reverse else decNat b f (n / b) ((n % b - 1) :: acc)
def dL (n : Nat) : List Nat := decNat 4096 200 n []
def dS (n : Nat) : List Nat := decNat 256 200 n []
def decH : Nat → Nat → List Nat → List (List Nat) → List (List Nat)
  | 0, _, cur, acc => (cur.reverse :: acc).reverse
  | f+1, n, cur, acc =>
    bif Nat.beq n 0 then (cur.reverse :: acc).reverse
    else bif Nat.beq (n % 256) 255 then decH f (n / 256) [] (cur.reverse :: acc)
    else decH f (n / 256) ((n % 256 - 1) :: cur) acc
def dH (n : Nat) : List (List Nat) := decH 4096 n [] []
def trip : List Nat → List (Nat × Nat × Nat)
  | a :: b :: c :: r => (a, b, c) :: trip r
  | _ => []
def aH (nc ns : Nat) : List (List Nat) := List.replicate 64 ((List.range ns).map (· + 100) ++ List.range nc)
def pH (n nc ns : Nat) : List (List Nat) := (decNat 16 64 n []).map (fun c => (List.range ns).map (· + 100) ++ c :: List.range nc)
def qH (pal ix : Nat) : List (List Nat) := (decNat 16 64 ix []).map (fun i => (dH pal).getD i [])
def bF (n off w : Nat) : Nat := (n >>> off) % (2 ^ w)
def tL : Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, _ => []
  | c+1, n, off, w => bF n off w :: tL c n (off + w) w
def pHs (nc ns wc ws n : Nat) : Nat → Nat → List (List Nat)
  | 0, _ => []
  | p+1, off =>
    ((bif Nat.beq (bF n off wc) 0 then [] else [bF n off wc - 1]) ++
      (bif Nat.beq (bF n (off + wc) ws) 0 then [] else [bF n (off + wc) ws + 99]) ++
      List.range nc ++ (List.range ns).map (· + 100)) :: pHs nc ns wc ws n p (off + wc + ws)
def mkSt (ws : List Nat) (n : Nat) : StD :=
  (ws, tL (bF n 0 7) n 22 12, tL (bF n 7 8) n (22 + 12 * bF n 0 7) 8,
    pHs (bF n 0 7) (bF n 7 8) (bF n 15 3) (bF n 18 4) n 64 (22 + 12 * bF n 0 7 + 8 * bF n 7 8))
def iW (m : Nat) (ws : List Nat) : List Nat :=
  (List.range 6).foldr (fun i acc => bif Nat.testBit m i then ins (xN i) acc else acc) ws
def mkSt2 (m : Nat) (ws : List Nat) (n : Nat) : StD := mkSt (iW m ws) n
def dC (n : Nat) : Nat × List (Nat × Nat × Nat) :=
  match decNat 256 200 n [] with
  | s :: ds => (s, trip ds)
  | [] => (0, [])
def dw (n : Nat) : Nat := n * 18446744073709551617
def w0 : Nat := dw 0xaaaaaaaaaaaaaaaa
def w1 : Nat := dw 0xcccccccccccccccc
def w2 : Nat := dw 0xf0f0f0f0f0f0f0f0
def w3 : Nat := dw 0xff00ff00ff00ff00
def w4 : Nat := dw 0xffff0000ffff0000
def w5 : Nat := dw 0xffffffff00000000
def w6 : Nat := dw 0x5050505050505050
def w7 : Nat := dw 0x3333333300000000
def w8 : Nat := dw 0x2222222222222222
def w9 : Nat := dw 0x4444444444444444
def w10 : Nat := dw 0xf0f00000f0f0000
def w11 : Nat := dw 0xa0a0a0a0a0a0a0a
def w12 : Nat := dw 0xff00ff00
def w13 : Nat := dw 0xcccccccc
def w14 : Nat := dw 0xff000000ff00
def w15 : Nat := dw 0xf0f00000f0f0
def w16 : Nat := dw 0xff00ff00000000
def w17 : Nat := dw 0xff000000ff0000
def w18 : Nat := dw 0x8888888888888888
def w19 : Nat := dw 0xcccccccc00000000
def w20 : Nat := dw 0xa0a0a0a0a0a0a0a0
def w21 : Nat := dw 0xf0f00000f0f00000
def w22 : Nat := dw 0xff00ff0000000000
def w23 : Nat := dw 0xff000000ff000000
def w24 : Nat := dw 0xff88ff88ff88ff88
def w25 : Nat := dw 0xffff8888ffff8888
def w26 : Nat := dw 0xffffccccffff0000
def w27 : Nat := dw 0xffa0ffa0ffa0ffa0
def w28 : Nat := dw 0xffffffffa0a0a0a0
def w29 : Nat := dw 0xfffffffff0f00000
def w30 : Nat := dw 0xfcfcfcfcf0f0f0f0
def w31 : Nat := dw 0xfff0fff0f0f0f0f0
def w32 : Nat := dw 0xfcfcccccfcfccccc
def w33 : Nat := dw 0xffccccccffcccccc
def w34 : Nat := dw 0xffaaaaaaffaaaaaa
def w35 : Nat := dw 0xffaaffaaaaaaaaaa
def w36 : Nat := dw 0x7700770077007700
def w37 : Nat := dw 0x7777000077770000
def w38 : Nat := dw 0x5f005f005f005f00
def w39 : Nat := dw 0x5f5f5f5f00000000
def w40 : Nat := dw 0xcc88cc88cc88cc88
def w41 : Nat := dw 0x3322332233223322
def w42 : Nat := dw 0xf0a0f0a0f0a0f0a0
def w43 : Nat := dw 0xf0a0f0a0f0a0f0a
def w44 : Nat := dw 0xffaa0000ffaa0000
def w45 : Nat := dw 0xffaa0000ffaa
def w46 : Nat := dw 0xffaaffaa00000000
def w47 : Nat := dw 0xffaaffaa
def w48 : Nat := dw 0xf0f0a0a0f0f0a0a0
def w49 : Nat := dw 0xf0f0a0a0f0f0a0a
def w50 : Nat := dw 0xff00ffaaff00ffaa
def w51 : Nat := dw 0xff005500ff005500
def w52 : Nat := dw 0xddddccccddddcccc
def w53 : Nat := dw 0x8888cccc8888cccc
def w54 : Nat := dw 0xcccccccc88888888
def w55 : Nat := dw 0x3333333322222222
def w56 : Nat := dw 0xff00ff00ffaaffaa
def w57 : Nat := dw 0xff00ff0055005500
def w58 : Nat := dw 0xf5f5f5f5f0f0f0f0
def w59 : Nat := dw 0xa0a0a0a0f0f0f0f0
def w60 : Nat := dw 0xa8a8a8a8a8a8a8a8
def w61 : Nat := dw 0x5454545454545454
def w62 : Nat := dw 0xffff0c0cffff0c0c
def w63 : Nat := dw 0xf3f30000f3f30000
def w64 : Nat := dw 0xffffffff30303030
def w65 : Nat := dw 0xcfcfcfcf00000000
def w66 : Nat := dw 0xffccffcc00000000
def w67 : Nat := dw 0xffccffcc
def w68 : Nat := dw 0xffff00ccffff00cc
def w69 : Nat := dw 0xff330000ff330000
def w70 : Nat := dw 0xbbaabbaabbaabbaa
def w71 : Nat := dw 0x88aa88aa88aa88aa
def w72 : Nat := dw 0xaaaa8888aaaa8888
def w73 : Nat := dw 0x5555444455554444
def w74 : Nat := dw 0xf0f0c0c0f0f0c0c0
def w75 : Nat := dw 0xf0f0c0c0f0f0c0c
def w76 : Nat := dw 0xff00cc00ff00cc00
def w77 : Nat := dw 0xff00cc00ff00cc
def w78 : Nat := dw 0xffffcccc00000000
def w79 : Nat := dw 0xffffcccc
def w80 : Nat := dw 0x30303030f0f0f0f0
def w81 : Nat := dw 0x33330000ffff0000
def w82 : Nat := dw 0xfff00000fff00000
def w83 : Nat := dw 0xfff00000fff0
def w84 : Nat := dw 0xffffffff00f000f0
def w85 : Nat := dw 0xff0fff0f00000000
def w86 : Nat := dw 0xafaaafaaafaaafaa
def w87 : Nat := dw 0xa0aaa0aaa0aaa0aa
def w88 : Nat := dw 0xc0ccccc0c0ccccc
def w89 : Nat := dw 0xf0fffff00000000
def w90 : Nat := dw 0xaaaaaaaaa0a0a0a0
def w91 : Nat := dw 0x5555555550505050
def w92 : Nat := dw 0xccccccccc0c0c0c0
def w93 : Nat := dw 0x3333333330303030
def w94 : Nat := dw 0xff00ff00f000f000
def w95 : Nat := dw 0xff00ff00f000f0
def w96 : Nat := dw 0xffff0000f0f00000
def w97 : Nat := dw 0xffff0000f0f0
def w98 : Nat := dw 0xaaaaaa00aaaaaa
def w99 : Nat := dw 0xcccccc00cccccc
def w100 : Nat := dw 0xaa00aaaaaaaaaa
def w101 : Nat := dw 0xf000f0f0f0f0f0
def w102 : Nat := dw 0xff00ff00ff000000
def w103 : Nat := dw 0xff00ff00ff0000
def w104 : Nat := dw 0xccccccccffffcccc
def w105 : Nat := dw 0xcccccccc0000cccc
def w106 : Nat := dw 0xf0f0fffff0f0f0f0
def w107 : Nat := dw 0xf0f00000f0f0f0f0
def w108 : Nat := dw 0xeeeeeeeeeeeeeeee
def w109 : Nat := dw 0xfafafafafafafafa
def w110 : Nat := dw 0xaa00aa00aa00aa00
def w111 : Nat := dw 0xffaaffaaffaaffaa
def w112 : Nat := dw 0xaa00aa00aa00aa
def w113 : Nat := dw 0x5500550055005500
def w114 : Nat := dw 0xaaaa0000aaaa0000
def w115 : Nat := dw 0xffffaaaaffffaaaa
def w116 : Nat := dw 0xaaaa0000aaaa
def w117 : Nat := dw 0x5555000055550000
def w118 : Nat := dw 0xaaaaaaaa00000000
def w119 : Nat := dw 0xffffffffaaaaaaaa
def w120 : Nat := dw 0xaaaaaaaa
def w121 : Nat := dw 0x5555555500000000
def w122 : Nat := dw 0xc0c0c0c0c0c0c0c0
def w123 : Nat := dw 0xfcfcfcfcfcfcfcfc
def w124 : Nat := dw 0xc0c0c0c0c0c0c0c
def w125 : Nat := dw 0x3030303030303030
def w126 : Nat := dw 0xcc00cc00cc00cc00
def w127 : Nat := dw 0xffccffccffccffcc
def w128 : Nat := dw 0xcc00cc00cc00cc
def w129 : Nat := dw 0x3300330033003300
def w130 : Nat := dw 0xcccc0000cccc0000
def w131 : Nat := dw 0xffffccccffffcccc
def w132 : Nat := dw 0xcccc0000cccc
def w133 : Nat := dw 0x3333000033330000
def w134 : Nat := dw 0xffffffffcccccccc
def w135 : Nat := dw 0xf000f000f000f000
def w136 : Nat := dw 0xfff0fff0fff0fff0
def w137 : Nat := dw 0xf000f000f000f0
def w138 : Nat := dw 0xf000f000f000f00
def w139 : Nat := dw 0xfffff0f0fffff0f0
def w140 : Nat := dw 0xf0f0f0f000000000
def w141 : Nat := dw 0xfffffffff0f0f0f0
def w142 : Nat := dw 0xf0f0f0f0
def w143 : Nat := dw 0xf0f0f0f00000000
def w144 : Nat := dw 0xffffff00ffffff00
def w145 : Nat := dw 0xffffffffff00ff00
def w146 : Nat := dw 0xffff000000000000
def w147 : Nat := dw 0xffffffffffff0000
def w148 : Nat := dw 0xffff0000
def w149 : Nat := dw 0xffff00000000
def w150 : Nat := 0xffffffffffffffff0000000000000000
def p3_T : Nat := 0xfeaacc00feaacc00feaacc00feaacc00
def p3_R : List Nat := [0, 1, 2, 3, 4]
def p3_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,24,28),(3,2,10),(4,1,17)]
theorem p3_B : baseOK p3_T p3_R p3_E = true := by decide +kernel
def p3_Z : List SliceD := []
theorem p3_Y : ∀ s ∈ p3_Z, SliceN p3_R p3_T s := by intro s h; cases h
noncomputable def p3_C : List (Nat × List (Nat × Nat × Nat)) := []
def p3_P : List (Nat × Nat) := [(8,10),(9,10),(8,11),(16,17),(17,20),(16,21),(3,10),(2,10),(12,28),(0,17),(10,12),(8,14),(20,28),(3,17),(1,17)]
noncomputable def p3_K : List CutV := p3_C.map (mkCut p3_Z)
theorem p3_W : ∀ c ∈ p3_K, CutP p3_R p3_T c := cutsGood p3_Y (by decide +kernel)
theorem p3_Q : p3_P.all (sepOK p3_T) = true := by decide +kernel
def p3_D3 : List StD := []
theorem p3_I3 : LevelN p3_R p3_T 3 p3_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p3_D4 : List StD := [
([w0,w1,w2,w3,w4],dL 0x0,dS 0xf0e0d0c0b0a090807060504030201,dH 0x716cff736dff716cff726d65ff716cff706f65ff6e6d68ff6c6b68ff6a6968ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p3_C4x0 : levelOK p3_T p3_K p3_P 3 (p3_D3.map Prod.fst) ((p3_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p3_I4 : LevelN p3_R p3_T 4 p3_D4 := levelStep p3_B p3_W p3_Q p3_I3 (chunks 64 p3_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p3_C4x0
  ))
theorem p3_L : LowN p3_R p3_T 5 := lowSearch p3_B p3_I4 (by decide +kernel)
def p4_T : Nat := 0xf0a0c000f0a0c000f0a0c000f0a0c000
def p4_R : List Nat := [0, 1, 2, 3, 4]
def p4_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21)]
theorem p4_B : baseOK p4_T p4_R p4_E = true := by decide +kernel
def p4_Z : List SliceD := []
theorem p4_Y : ∀ s ∈ p4_Z, SliceN p4_R p4_T s := by intro s h; cases h
noncomputable def p4_C : List (Nat × List (Nat × Nat × Nat)) := []
def p4_P : List (Nat × Nat) := [(12,14),(13,14),(12,15),(10,14),(11,14),(10,15),(6,14),(7,14),(6,15),(12,28),(5,21),(17,21),(20,28),(7,21)]
noncomputable def p4_K : List CutV := p4_C.map (mkCut p4_Z)
theorem p4_W : ∀ c ∈ p4_K, CutP p4_R p4_T c := cutsGood p4_Y (by decide +kernel)
theorem p4_Q : p4_P.all (sepOK p4_T) = true := by decide +kernel
def p4_D3 : List StD := []
theorem p4_I3 : LevelN p4_R p4_T 3 p4_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p4_D4 : List StD := [
([w0,w1,w2,w3,w4],dL 0x0,dS 0xe0d0c0b0a090807060504030201,dH 0x716bff7068ff7068ff726e65ff716bff7068ff6f6eff6d6c6bff6a6968ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p4_C4x0 : levelOK p4_T p4_K p4_P 3 (p4_D3.map Prod.fst) ((p4_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p4_I4 : LevelN p4_R p4_T 4 p4_D4 := levelStep p4_B p4_W p4_Q p4_I3 (chunks 64 p4_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p4_C4x0
  ))
theorem p4_L : LowN p4_R p4_T 5 := lowSearch p4_B p4_I4 (by decide +kernel)
def p5_T : Nat := 0xf800c800f800c800f800c800f800c800
def p5_R : List Nat := [0, 1, 2, 3, 4]
def p5_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,10,14),(3,3,11),(4,12,28)]
theorem p5_B : baseOK p5_T p5_R p5_E = true := by decide +kernel
def p5_Z : List SliceD := []
theorem p5_Y : ∀ s ∈ p5_Z, SliceN p5_R p5_T s := by intro s h; cases h
noncomputable def p5_C : List (Nat × List (Nat × Nat × Nat)) := []
def p5_P : List (Nat × Nat) := [(12,14),(9,11),(10,11),(25,28),(10,14),(6,14),(2,11),(11,26),(10,27),(20,28),(11,25),(9,27),(3,11),(14,26),(8,28)]
noncomputable def p5_K : List CutV := p5_C.map (mkCut p5_Z)
theorem p5_W : ∀ c ∈ p5_K, CutP p5_R p5_T c := cutsGood p5_Y (by decide +kernel)
theorem p5_Q : p5_P.all (sepOK p5_T) = true := by decide +kernel
def p5_D3 : List StD := []
theorem p5_I3 : LevelN p5_R p5_T 3 p5_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p5_D4 : List StD := [
([w0,w1,w2,w3,w4],dL 0x0,dS 0xf0e0d0c0b0a090807060504030201,dH 0x6e6aff737269ff716aff706f65ff6e6aff6665ff6d6c67ff6b6a67ff696867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p5_C4x0 : levelOK p5_T p5_K p5_P 3 (p5_D3.map Prod.fst) ((p5_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p5_I4 : LevelN p5_R p5_T 4 p5_D4 := levelStep p5_B p5_W p5_Q p5_I3 (chunks 64 p5_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p5_C4x0
  ))
theorem p5_L : LowN p5_R p5_T 5 := lowSearch p5_B p5_I4 (by decide +kernel)
def p6_T : Nat := 0xffa8cc88ffa8cc88ffa8cc88ffa8cc88
def p6_R : List Nat := [0, 1, 2, 3, 4]
def p6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,17,21),(3,2,10),(4,5,21)]
theorem p6_B : baseOK p6_T p6_R p6_E = true := by decide +kernel
def p6_Z : List SliceD := []
theorem p6_Y : ∀ s ∈ p6_Z, SliceN p6_R p6_T s := by intro s h; cases h
noncomputable def p6_C : List (Nat × List (Nat × Nat × Nat)) := []
def p6_P : List (Nat × Nat) := [(8,10),(1,3),(2,3),(3,6),(2,7),(17,24),(2,10),(3,18),(2,19),(3,5),(1,7),(3,17),(1,19),(6,10),(2,14),(8,24),(5,21)]
noncomputable def p6_K : List CutV := p6_C.map (mkCut p6_Z)
theorem p6_W : ∀ c ∈ p6_K, CutP p6_R p6_T c := cutsGood p6_Y (by decide +kernel)
theorem p6_Q : p6_P.all (sepOK p6_T) = true := by decide +kernel
def p6_D3 : List StD := []
theorem p6_I3 : LevelN p6_R p6_T 3 p6_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p6_D4 : List StD := [
([w0,w1,w2,w3,w4],dL 0x0,dS 0x11100f0e0d0c0b0a090807060504030201,dH 0x75746bff7574ff73726bff717065ff6665ff6f6e65ff6d6c67ff6b6a67ff696867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p6_C4x0 : levelOK p6_T p6_K p6_P 3 (p6_D3.map Prod.fst) ((p6_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p6_I4 : LevelN p6_R p6_T 4 p6_D4 := levelStep p6_B p6_W p6_Q p6_I3 (chunks 64 p6_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p6_C4x0
  ))
theorem p6_L : LowN p6_R p6_T 5 := lowSearch p6_B p6_I4 (by decide +kernel)
def p7_T : Nat := 0xf8c80000f8c80000f8c80000f8c80000
def p7_R : List Nat := [0, 1, 2, 3, 4]
def p7_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,18,22),(3,20,28),(4,3,19)]
theorem p7_B : baseOK p7_T p7_R p7_E = true := by decide +kernel
def p7_Z : List SliceD := []
theorem p7_Y : ∀ s ∈ p7_Z, SliceN p7_R p7_T s := by intro s h; cases h
noncomputable def p7_C : List (Nat × List (Nat × Nat × Nat)) := []
def p7_P : List (Nat × Nat) := [(20,22),(17,19),(18,19),(25,28),(18,22),(19,26),(18,27),(6,22),(2,19),(19,25),(17,27),(12,28),(22,26),(16,28),(3,19)]
noncomputable def p7_K : List CutV := p7_C.map (mkCut p7_Z)
theorem p7_W : ∀ c ∈ p7_K, CutP p7_R p7_T c := cutsGood p7_Y (by decide +kernel)
theorem p7_Q : p7_P.all (sepOK p7_T) = true := by decide +kernel
def p7_D3 : List StD := []
theorem p7_I3 : LevelN p7_R p7_T 3 p7_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p7_D4 : List StD := [
([w0,w1,w2,w3,w4],dL 0x0,dS 0xf0e0d0c0b0a090807060504030201,dH 0x706cff736cff727169ff706cff6f6e65ff6665ff6d6c67ff6b6a67ff696867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p7_C4x0 : levelOK p7_T p7_K p7_P 3 (p7_D3.map Prod.fst) ((p7_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p7_I4 : LevelN p7_R p7_T 4 p7_D4 := levelStep p7_B p7_W p7_Q p7_I3 (chunks 64 p7_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p7_C4x0
  ))
theorem p7_L : LowN p7_R p7_T 5 := lowSearch p7_B p7_I4 (by decide +kernel)
def p8_T : Nat := 0xffa8f0a0ffa8f0a0ffa8f0a0ffa8f0a0
def p8_R : List Nat := [0, 1, 2, 3, 4]
def p8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,17,19),(2,1,5),(3,4,12),(4,3,19)]
theorem p8_B : baseOK p8_T p8_R p8_E = true := by decide +kernel
def p8_Z : List SliceD := []
theorem p8_Y : ∀ s ∈ p8_Z, SliceN p8_R p8_T s := by intro s h; cases h
noncomputable def p8_C : List (Nat × List (Nat × Nat × Nat)) := []
def p8_P : List (Nat × Nat) := [(4,5),(5,6),(4,7),(8,12),(0,5),(17,24),(4,12),(3,19),(2,19),(3,5),(1,7),(6,12),(4,14),(8,24),(1,5),(5,17)]
noncomputable def p8_K : List CutV := p8_C.map (mkCut p8_Z)
theorem p8_W : ∀ c ∈ p8_K, CutP p8_R p8_T c := cutsGood p8_Y (by decide +kernel)
theorem p8_Q : p8_P.all (sepOK p8_T) = true := by decide +kernel
def p8_D3 : List StD := []
theorem p8_I3 : LevelN p8_R p8_T 3 p8_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p8_D4 : List StD := [
([w0,w1,w2,w3,w4],dL 0x0,dS 0x100f0e0d0c0b0a090807060504030201,dH 0x726c6bff746c68ff7368ff726cff71706bff6f6e68ff6d6c65ff6b6a65ff696865ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p8_C4x0 : levelOK p8_T p8_K p8_P 3 (p8_D3.map Prod.fst) ((p8_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p8_I4 : LevelN p8_R p8_T 4 p8_D4 := levelStep p8_B p8_W p8_Q p8_I3 (chunks 64 p8_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p8_C4x0
  ))
theorem p8_L : LowN p8_R p8_T 5 := lowSearch p8_B p8_I4 (by decide +kernel)
def p2_T : Nat := 0xffa8cc88f0a00000ffa8cc88f0a00000
def p2_R : List Nat := [0, 1, 2, 3, 4, 5]
def p2_E : List (Nat × Nat × Nat) := [(0,20,21),(1,33,35),(2,17,21),(3,20,28),(4,5,21),(5,3,35)]
theorem p2_B : baseOK p2_T p2_R p2_E = true := by decide +kernel
theorem p2_S0 : SliceN p2_R p2_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4, 5]) := mkSlice (w:=1) p2_B p3_B p3_L (by decide +kernel)
theorem p2_S1 : SliceN p2_R p2_T (0x55555555555555555555555555555555,5,[1, 2, 3, 4, 5]) := mkSlice (w:=0) p2_B p4_B p4_L (by decide +kernel)
theorem p2_S2 : SliceN p2_R p2_T (0x33333333333333333333333333333333,5,[0, 2, 3, 4, 5]) := mkSlice (w:=0) p2_B p5_B p5_L (by decide +kernel)
theorem p2_S3 : SliceN p2_R p2_T (0xffffffff00000000ffffffff00000000,5,[0, 1, 2, 3, 4]) := mkSlice (w:=32) p2_B p6_B p6_L (by decide +kernel)
theorem p2_S4 : SliceN p2_R p2_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0, 1, 3, 4, 5]) := mkSlice (w:=0) p2_B p7_B p7_L (by decide +kernel)
theorem p2_S5 : SliceN p2_R p2_T (0xffff0000ffff0000ffff0000ffff0000,5,[0, 1, 2, 3, 5]) := mkSlice (w:=16) p2_B p8_B p8_L (by decide +kernel)
def p2_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4, 5]),(0x55555555555555555555555555555555,5,[1, 2, 3, 4, 5]),(0x33333333333333333333333333333333,5,[0, 2, 3, 4, 5]),(0xffffffff00000000ffffffff00000000,5,[0, 1, 2, 3, 4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0, 1, 3, 4, 5]),(0xffff0000ffff0000ffff0000ffff0000,5,[0, 1, 2, 3, 5])]
theorem p2_Y : ∀ s ∈ p2_Z, SliceN p2_R p2_T s := by
  unfold p2_Z
  simp only [List.forall_mem_cons]
  exact ⟨p2_S0,p2_S1,p2_S2,p2_S3,p2_S4,p2_S5,by simp⟩
noncomputable def p2_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2,dC 0x3,dC 0x4,dC 0x5,dC 0x6]
def p2_P : List (Nat × Nat) := [(40,42),(20,21),(33,35),(22,23),(24,28),(34,35),(17,21),(20,28),(49,57),(19,23),(37,39),(22,30),(5,21),(7,23),(49,51),(24,56),(1,35),(40,56),(3,35)]
noncomputable def p2_K : List CutV := p2_C.map (mkCut p2_Z)
theorem p2_W : ∀ c ∈ p2_K, CutP p2_R p2_T c := cutsGood p2_Y (by decide +kernel)
theorem p2_Q : p2_P.all (sepOK p2_T) = true := by decide +kernel
def p2_D5 : List StD := []
theorem p2_I5 : LevelN p2_R p2_T 5 p2_D5 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p2_D6 : List StD := [
([w0,w1,w2,w3,w4,w5],dL 0x6005004003002001,dS 0x131211100f0e0d0c0b0a090807060504030201,dH 0x710604ff777404ff767106ff690504ff7671690605ff6d6c6b69ff7574650403ff73727165ff706c6765ff6f6e6965ff0201ff0201ff6d6c660201ff6b6a6966ff68676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p2_C6x0 : levelOK p2_T p2_K p2_P 5 (p2_D5.map Prod.fst) ((p2_D6.drop (0*64)).take 64) = true := by decide +kernel
theorem p2_I6 : LevelN p2_R p2_T 6 p2_D6 := levelStep p2_B p2_W p2_Q p2_I5 (chunks 64 p2_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p2_C6x0
  ))
theorem p2_L : LowN p2_R p2_T 7 := lowSearch p2_B p2_I6 (by decide +kernel)
def p10_T : Nat := 0xfeaacc88feaacc88feaacc88feaacc88
def p10_R : List Nat := [0, 1, 2, 3, 4]
def p10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,24,28),(3,2,10),(4,1,17)]
theorem p10_B : baseOK p10_T p10_R p10_E = true := by decide +kernel
def p10_Z : List SliceD := []
theorem p10_Y : ∀ s ∈ p10_Z, SliceN p10_R p10_T s := by intro s h; cases h
noncomputable def p10_C : List (Nat × List (Nat × Nat × Nat)) := []
def p10_P : List (Nat × Nat) := [(8,10),(1,3),(2,3),(3,6),(2,7),(17,24),(2,10),(1,17),(0,17),(3,5),(1,7),(10,24),(6,10),(2,14),(5,17),(1,21),(9,17)]
noncomputable def p10_K : List CutV := p10_C.map (mkCut p10_Z)
theorem p10_W : ∀ c ∈ p10_K, CutP p10_R p10_T c := cutsGood p10_Y (by decide +kernel)
theorem p10_Q : p10_P.all (sepOK p10_T) = true := by decide +kernel
def p10_D3 : List StD := []
theorem p10_I3 : LevelN p10_R p10_T 3 p10_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p10_D4 : List StD := [
([w0,w1,w2,w3,w4],dL 0x0,dS 0x11100f0e0d0c0b0a090807060504030201,dH 0x756c6bff74736cff72716bff706c65ff6665ff6f6e65ff6d6c67ff6b6a67ff696867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p10_C4x0 : levelOK p10_T p10_K p10_P 3 (p10_D3.map Prod.fst) ((p10_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p10_I4 : LevelN p10_R p10_T 4 p10_D4 := levelStep p10_B p10_W p10_Q p10_I3 (chunks 64 p10_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p10_C4x0
  ))
theorem p10_L : LowN p10_R p10_T 5 := lowSearch p10_B p10_I4 (by decide +kernel)
def p11_T : Nat := 0xfac8fa88fac8fa88fac8fa88fac8fa88
def p11_R : List Nat := [0, 1, 2, 3, 4]
def p11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,1,9),(4,6,22)]
theorem p11_B : baseOK p11_T p11_R p11_E = true := by decide +kernel
def p11_Z : List SliceD := []
theorem p11_Y : ∀ s ∈ p11_Z, SliceN p11_R p11_T s := by intro s h; cases h
noncomputable def p11_C : List (Nat × List (Nat × Nat × Nat)) := []
def p11_P : List (Nat × Nat) := [(8,9),(1,3),(0,3),(3,6),(2,7),(2,3),(3,18),(2,19),(3,5),(1,7),(6,12),(1,9),(3,17),(1,19),(5,9),(0,12),(8,12),(6,22),(2,22),(9,17)]
noncomputable def p11_K : List CutV := p11_C.map (mkCut p11_Z)
theorem p11_W : ∀ c ∈ p11_K, CutP p11_R p11_T c := cutsGood p11_Y (by decide +kernel)
theorem p11_Q : p11_P.all (sepOK p11_T) = true := by decide +kernel
def p11_D3 : List StD := []
theorem p11_I3 : LevelN p11_R p11_T 3 p11_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p11_D4 : List StD := [
([w0,w1,w2,w3,w4],dL 0x0,dS 0x14131211100f0e0d0c0b0a090807060504030201,dH 0x787670ff777675ff747370ff727166ff706f66ff6e6d66ff6c6b65ff6a65ff696865ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p11_C4x0 : levelOK p11_T p11_K p11_P 3 (p11_D3.map Prod.fst) ((p11_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p11_I4 : LevelN p11_R p11_T 4 p11_D4 := levelStep p11_B p11_W p11_Q p11_I3 (chunks 64 p11_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p11_C4x0
  ))
theorem p11_L : LowN p11_R p11_T 5 := lowSearch p11_B p11_I4 (by decide +kernel)
def p12_T : Nat := 0xfac0fac0fac0fac0fac0fac0fac0fac0
def p12_R : List Nat := [0, 1, 2, 3]
def p12_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem p12_B : baseOK p12_T p12_R p12_E = true := by decide +kernel
def p12_Z : List SliceD := []
theorem p12_Y : ∀ s ∈ p12_Z, SliceN p12_R p12_T s := by intro s h; cases h
noncomputable def p12_C : List (Nat × List (Nat × Nat × Nat)) := []
def p12_P : List (Nat × Nat) := [(4,6),(5,6),(4,7),(2,6),(3,6),(2,7),(4,12),(1,9),(8,12),(3,9)]
noncomputable def p12_K : List CutV := p12_C.map (mkCut p12_Z)
theorem p12_W : ∀ c ∈ p12_K, CutP p12_R p12_T c := cutsGood p12_Y (by decide +kernel)
theorem p12_Q : p12_P.all (sepOK p12_T) = true := by decide +kernel
def p12_D2 : List StD := []
theorem p12_I2 : LevelN p12_R p12_T 2 p12_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p12_D3 : List StD := [
([w0,w1,w2,w3],dL 0x0,dS 0xa090807060504030201,dH 0x6d68ff6e6b65ff6d68ff6c6bff6a6968ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p12_C3x0 : levelOK p12_T p12_K p12_P 2 (p12_D2.map Prod.fst) ((p12_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p12_I3 : LevelN p12_R p12_T 3 p12_D3 := levelStep p12_B p12_W p12_Q p12_I2 (chunks 64 p12_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p12_C3x0
  ))
theorem p12_L : LowN p12_R p12_T 4 := lowSearch p12_B p12_I3 (by decide +kernel)
def p13_T : Nat := 0xffccf080ffccf080ffccf080ffccf080
def p13_R : List Nat := [0, 1, 2, 3, 4]
def p13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,4,12),(4,2,18)]
theorem p13_B : baseOK p13_T p13_R p13_E = true := by decide +kernel
def p13_Z : List SliceD := []
theorem p13_Y : ∀ s ∈ p13_Z, SliceN p13_R p13_T s := by intro s h; cases h
noncomputable def p13_C : List (Nat × List (Nat × Nat × Nat)) := []
def p13_P : List (Nat × Nat) := [(16,18),(5,7),(8,12),(3,7),(6,7),(5,12),(4,12),(3,18),(2,18),(6,12),(6,18),(10,18)]
noncomputable def p13_K : List CutV := p13_C.map (mkCut p13_Z)
theorem p13_W : ∀ c ∈ p13_K, CutP p13_R p13_T c := cutsGood p13_Y (by decide +kernel)
theorem p13_Q : p13_P.all (sepOK p13_T) = true := by decide +kernel
def p13_D3 : List StD := []
theorem p13_I3 : LevelN p13_R p13_T 3 p13_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p13_D4 : List StD := [
([w0,w1,w2,w3,w4],dL 0x0,dS 0xc0b0a090807060504030201,dH 0x706d6bff6f6d67ff6867ff6665ff6e6b65ff6665ff6d6c69ff6b6a69ff6867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p13_C4x0 : levelOK p13_T p13_K p13_P 3 (p13_D3.map Prod.fst) ((p13_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p13_I4 : LevelN p13_R p13_T 4 p13_D4 := levelStep p13_B p13_W p13_Q p13_I3 (chunks 64 p13_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p13_C4x0
  ))
theorem p13_L : LowN p13_R p13_T 5 := lowSearch p13_B p13_I4 (by decide +kernel)
def p14_T : Nat := 0xf8c8f8c8f8c8f8c8f8c8f8c8f8c8f8c8
def p14_R : List Nat := [0, 1, 2, 3]
def p14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,4,12)]
theorem p14_B : baseOK p14_T p14_R p14_E = true := by decide +kernel
def p14_Z : List SliceD := []
theorem p14_Y : ∀ s ∈ p14_Z, SliceN p14_R p14_T s := by intro s h; cases h
noncomputable def p14_C : List (Nat × List (Nat × Nat × Nat)) := []
def p14_P : List (Nat × Nat) := [(4,6),(1,3),(2,3),(9,12),(2,6),(3,10),(2,11),(3,9),(1,11),(6,10),(0,12)]
noncomputable def p14_K : List CutV := p14_C.map (mkCut p14_Z)
theorem p14_W : ∀ c ∈ p14_K, CutP p14_R p14_T c := cutsGood p14_Y (by decide +kernel)
theorem p14_Q : p14_P.all (sepOK p14_T) = true := by decide +kernel
def p14_D2 : List StD := []
theorem p14_I2 : LevelN p14_R p14_T 2 p14_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p14_D3 : List StD := [
([w0,w1,w2,w3],dL 0x0,dS 0xb0a090807060504030201,dH 0x6f6e69ff6d6c65ff6665ff6b6a67ff696867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p14_C3x0 : levelOK p14_T p14_K p14_P 2 (p14_D2.map Prod.fst) ((p14_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p14_I3 : LevelN p14_R p14_T 3 p14_D3 := levelStep p14_B p14_W p14_Q p14_I2 (chunks 64 p14_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p14_C3x0
  ))
theorem p14_L : LowN p14_R p14_T 4 := lowSearch p14_B p14_I3 (by decide +kernel)
def p15_T : Nat := 0xa888a080a888a080a888a080a888a080
def p15_R : List Nat := [0, 1, 2, 3, 4]
def p15_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
theorem p15_B : baseOK p15_T p15_R p15_E = true := by decide +kernel
def p15_Z : List SliceD := []
theorem p15_Y : ∀ s ∈ p15_Z, SliceN p15_R p15_T s := by intro s h; cases h
noncomputable def p15_C : List (Nat × List (Nat × Nat × Nat)) := []
def p15_P : List (Nat × Nat) := [(12,13),(5,7),(4,7),(18,19),(9,13),(1,7),(19,25),(5,13),(3,19),(1,19),(3,7),(13,25),(11,19)]
noncomputable def p15_K : List CutV := p15_C.map (mkCut p15_Z)
theorem p15_W : ∀ c ∈ p15_K, CutP p15_R p15_T c := cutsGood p15_Y (by decide +kernel)
theorem p15_Q : p15_P.all (sepOK p15_T) = true := by decide +kernel
def p15_D3 : List StD := []
theorem p15_I3 : LevelN p15_R p15_T 3 p15_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p15_D4 : List StD := [
([w0,w1,w2,w3,w4],dL 0x0,dS 0xd0c0b0a090807060504030201,dH 0x716d6cff706d69ff6f69ff6e6d66ff6c6b66ff6a6966ff6865ff6865ff6865ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p15_C4x0 : levelOK p15_T p15_K p15_P 3 (p15_D3.map Prod.fst) ((p15_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p15_I4 : LevelN p15_R p15_T 4 p15_D4 := levelStep p15_B p15_W p15_Q p15_I3 (chunks 64 p15_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p15_C4x0
  ))
theorem p15_L : LowN p15_R p15_T 5 := lowSearch p15_B p15_I4 (by decide +kernel)
def p16_T : Nat := 0xcc888080cc888080cc888080cc888080
def p16_R : List Nat := [0, 1, 2, 3, 4]
def p16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,18,26),(4,3,19)]
theorem p16_B : baseOK p16_T p16_R p16_E = true := by decide +kernel
def p16_Z : List SliceD := []
theorem p16_Y : ∀ s ∈ p16_Z, SliceN p16_R p16_T s := by intro s h; cases h
noncomputable def p16_C : List (Nat × List (Nat × Nat × Nat)) := []
def p16_P : List (Nat × Nat) := [(24,26),(5,7),(18,19),(3,7),(2,7),(7,14),(6,15),(6,7),(7,11),(3,15),(14,26),(3,19),(11,19),(2,26)]
noncomputable def p16_K : List CutV := p16_C.map (mkCut p16_Z)
theorem p16_W : ∀ c ∈ p16_K, CutP p16_R p16_T c := cutsGood p16_Y (by decide +kernel)
theorem p16_Q : p16_P.all (sepOK p16_T) = true := by decide +kernel
def p16_D3 : List StD := []
theorem p16_I3 : LevelN p16_R p16_T 3 p16_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p16_D4 : List StD := [
([w0,w1,w2,w3,w4],dL 0x0,dS 0xe0d0c0b0a090807060504030201,dH 0x727170ff706f68ff6e6d68ff6665ff6665ff6665ff6c67ff6b6a67ff696867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p16_C4x0 : levelOK p16_T p16_K p16_P 3 (p16_D3.map Prod.fst) ((p16_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p16_I4 : LevelN p16_R p16_T 4 p16_D4 := levelStep p16_B p16_W p16_Q p16_I3 (chunks 64 p16_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p16_C4x0
  ))
theorem p16_L : LowN p16_R p16_T 5 := lowSearch p16_B p16_I4 (by decide +kernel)
def p17_T : Nat := 0xf0a08080f0a08080f0a08080f0a08080
def p17_R : List Nat := [0, 1, 2, 3, 4]
def p17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,20,28),(4,5,21)]
theorem p17_B : baseOK p17_T p17_R p17_E = true := by decide +kernel
def p17_Z : List SliceD := []
theorem p17_Y : ∀ s ∈ p17_Z, SliceN p17_R p17_T s := by intro s h; cases h
noncomputable def p17_C : List (Nat × List (Nat × Nat × Nat)) := []
def p17_P : List (Nat × Nat) := [(20,21),(5,7),(4,7),(24,28),(2,7),(7,14),(6,15),(6,7),(1,7),(7,13),(5,15),(14,28),(5,21),(3,7),(13,21),(4,28)]
noncomputable def p17_K : List CutV := p17_C.map (mkCut p17_Z)
theorem p17_W : ∀ c ∈ p17_K, CutP p17_R p17_T c := cutsGood p17_Y (by decide +kernel)
theorem p17_Q : p17_P.all (sepOK p17_T) = true := by decide +kernel
def p17_D3 : List StD := []
theorem p17_I3 : LevelN p17_R p17_T 3 p17_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p17_D4 : List StD := [
([w0,w1,w2,w3,w4],dL 0x0,dS 0x100f0e0d0c0b0a090807060504030201,dH 0x747371ff7268ff7268ff717066ff6f6e66ff6d6866ff6c65ff6b6a65ff696865ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p17_C4x0 : levelOK p17_T p17_K p17_P 3 (p17_D3.map Prod.fst) ((p17_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p17_I4 : LevelN p17_R p17_T 4 p17_D4 := levelStep p17_B p17_W p17_Q p17_I3 (chunks 64 p17_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p17_C4x0
  ))
theorem p17_L : LowN p17_R p17_T 5 := lowSearch p17_B p17_I4 (by decide +kernel)
def p18_T : Nat := 0xeac8eac8eac8eac8eac8eac8eac8eac8
def p18_R : List Nat := [0, 1, 2, 3]
def p18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem p18_B : baseOK p18_T p18_R p18_E = true := by decide +kernel
def p18_Z : List SliceD := []
theorem p18_Y : ∀ s ∈ p18_Z, SliceN p18_R p18_T s := by intro s h; cases h
noncomputable def p18_C : List (Nat × List (Nat × Nat × Nat)) := []
def p18_P : List (Nat × Nat) := [(4,6),(1,3),(2,3),(9,12),(2,6),(1,9),(0,9),(6,12),(5,9)]
noncomputable def p18_K : List CutV := p18_C.map (mkCut p18_Z)
theorem p18_W : ∀ c ∈ p18_K, CutP p18_R p18_T c := cutsGood p18_Y (by decide +kernel)
theorem p18_Q : p18_P.all (sepOK p18_T) = true := by decide +kernel
def p18_D2 : List StD := []
theorem p18_I2 : LevelN p18_R p18_T 2 p18_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p18_D3 : List StD := [
([w0,w1,w2,w3],dL 0x0,dS 0x90807060504030201,dH 0x6d6a69ff6c6a65ff6665ff6b6a67ff696867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p18_C3x0 : levelOK p18_T p18_K p18_P 2 (p18_D2.map Prod.fst) ((p18_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p18_I3 : LevelN p18_R p18_T 3 p18_D3 := levelStep p18_B p18_W p18_Q p18_I2 (chunks 64 p18_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p18_C3x0
  ))
theorem p18_L : LowN p18_R p18_T 4 := lowSearch p18_B p18_I3 (by decide +kernel)
def p19_T : Nat := 0xfa88fa88fa88fa88fa88fa88fa88fa88
def p19_R : List Nat := [0, 1, 2, 3]
def p19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,1,9)]
theorem p19_B : baseOK p19_T p19_R p19_E = true := by decide +kernel
def p19_Z : List SliceD := []
theorem p19_Y : ∀ s ∈ p19_Z, SliceN p19_R p19_T s := by intro s h; cases h
noncomputable def p19_C : List (Nat × List (Nat × Nat × Nat)) := []
def p19_P : List (Nat × Nat) := [(8,9),(1,3),(0,3),(3,6),(2,7),(2,3),(3,5),(1,7),(6,12),(1,9),(5,9),(0,12)]
noncomputable def p19_K : List CutV := p19_C.map (mkCut p19_Z)
theorem p19_W : ∀ c ∈ p19_K, CutP p19_R p19_T c := cutsGood p19_Y (by decide +kernel)
theorem p19_Q : p19_P.all (sepOK p19_T) = true := by decide +kernel
def p19_D2 : List StD := []
theorem p19_I2 : LevelN p19_R p19_T 2 p19_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p19_D3 : List StD := [
([w0,w1,w2,w3],dL 0x0,dS 0xc0b0a090807060504030201,dH 0x706f6eff6e6d66ff6c6b66ff6a65ff696865ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p19_C3x0 : levelOK p19_T p19_K p19_P 2 (p19_D2.map Prod.fst) ((p19_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p19_I3 : LevelN p19_R p19_T 3 p19_D3 := levelStep p19_B p19_W p19_Q p19_I2 (chunks 64 p19_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p19_C3x0
  ))
theorem p19_L : LowN p19_R p19_T 4 := lowSearch p19_B p19_I3 (by decide +kernel)
def p20_T : Nat := 0xfafac888fafac888fafac888fafac888
def p20_R : List Nat := [0, 1, 2, 3, 4]
def p20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,1,17)]
theorem p20_B : baseOK p20_T p20_R p20_E = true := by decide +kernel
def p20_Z : List SliceD := []
theorem p20_Y : ∀ s ∈ p20_Z, SliceN p20_R p20_T s := by intro s h; cases h
noncomputable def p20_C : List (Nat × List (Nat × Nat × Nat)) := []
def p20_P : List (Nat × Nat) := [(12,14),(1,3),(2,3),(3,6),(2,7),(3,10),(2,11),(1,17),(0,17),(6,20),(16,20),(6,14),(2,14),(10,14),(9,17)]
noncomputable def p20_K : List CutV := p20_C.map (mkCut p20_Z)
theorem p20_W : ∀ c ∈ p20_K, CutP p20_R p20_T c := cutsGood p20_Y (by decide +kernel)
theorem p20_Q : p20_P.all (sepOK p20_T) = true := by decide +kernel
def p20_D3 : List StD := []
theorem p20_I3 : LevelN p20_R p20_T 3 p20_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p20_D4 : List StD := [
([w0,w1,w2,w3,w4],dL 0x0,dS 0xf0e0d0c0b0a090807060504030201,dH 0x73706cff726f6cff71706fff6e6c65ff6665ff6665ff6d6c67ff6b6a67ff696867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p20_C4x0 : levelOK p20_T p20_K p20_P 3 (p20_D3.map Prod.fst) ((p20_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p20_I4 : LevelN p20_R p20_T 4 p20_D4 := levelStep p20_B p20_W p20_Q p20_I3 (chunks 64 p20_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p20_C4x0
  ))
theorem p20_L : LowN p20_R p20_T 5 := lowSearch p20_B p20_I4 (by decide +kernel)
def p9_T : Nat := 0xffa8cc88f0a08080ffa8cc88f0a08080
def p9_R : List Nat := [0, 1, 2, 3, 4, 5]
def p9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,20,28),(4,5,21),(5,3,35)]
theorem p9_B : baseOK p9_T p9_R p9_E = true := by decide +kernel
theorem p9_S0 : SliceN p9_R p9_T (0x55555555555555555555555555555555,5,[1, 2, 3, 4, 5]) := mkSlice (w:=0) p9_B p4_B p4_L (by decide +kernel)
theorem p9_S1 : SliceN p9_R p9_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4, 5]) := mkSlice (w:=1) p9_B p10_B p10_L (by decide +kernel)
theorem p9_S2 : SliceN p9_R p9_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0, 1, 3, 4, 5]) := mkSlice (w:=4) p9_B p11_B p11_L (by decide +kernel)
theorem p9_S3 : SliceN p9_R p9_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0, 1, 3, 4, 5]) := mkSlice (w:=0) p9_B p7_B p7_L (by decide +kernel)
theorem p9_S4 : SliceN p9_R p9_T (0x55005500550055005500550055005500,4,[1, 2, 4, 5]) := mkSlice (w:=8) p9_B p12_B p12_L (by decide +kernel)
theorem p9_S5 : SliceN p9_R p9_T (0x33333333333333333333333333333333,5,[0, 2, 3, 4, 5]) := mkSlice (w:=0) p9_B p5_B p5_L (by decide +kernel)
theorem p9_S6 : SliceN p9_R p9_T (0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0, 1, 2, 4, 5]) := mkSlice (w:=8) p9_B p13_B p13_L (by decide +kernel)
theorem p9_S7 : SliceN p9_R p9_T (0x33330000333300003333000033330000,4,[0, 2, 3, 5]) := mkSlice (w:=16) p9_B p14_B p14_L (by decide +kernel)
theorem p9_S8 : SliceN p9_R p9_T (0xff00ff00ff00ff00ff00ff00ff00ff,5,[0, 1, 2, 4, 5]) := mkSlice (w:=0) p9_B p15_B p15_L (by decide +kernel)
theorem p9_S9 : SliceN p9_R p9_T (0xffff0000ffff0000ffff0000ffff0000,5,[0, 1, 2, 3, 5]) := mkSlice (w:=16) p9_B p8_B p8_L (by decide +kernel)
theorem p9_S10 : SliceN p9_R p9_T (0xffff0000ffff0000ffff0000ffff,5,[0, 1, 2, 3, 5]) := mkSlice (w:=0) p9_B p16_B p16_L (by decide +kernel)
theorem p9_S11 : SliceN p9_R p9_T (0xffffffff00000000ffffffff00000000,5,[0, 1, 2, 3, 4]) := mkSlice (w:=32) p9_B p6_B p6_L (by decide +kernel)
theorem p9_S12 : SliceN p9_R p9_T (0xffffffff00000000ffffffff,5,[0, 1, 2, 3, 4]) := mkSlice (w:=0) p9_B p17_B p17_L (by decide +kernel)
theorem p9_S13 : SliceN p9_R p9_T (0xaa00aa00aa00aa00aa00aa00aa00aa,4,[1, 2, 4, 5]) := mkSlice (w:=1) p9_B p18_B p18_L (by decide +kernel)
theorem p9_S14 : SliceN p9_R p9_T (0xcccc0000cccc0000cccc0000cccc,4,[0, 2, 3, 5]) := mkSlice (w:=2) p9_B p19_B p19_L (by decide +kernel)
theorem p9_S15 : SliceN p9_R p9_T (0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4, 5]) := mkSlice (w:=2) p9_B p20_B p20_L (by decide +kernel)
theorem p9_S16 : SliceN p9_R p9_T (0xf0f0f0f000000000f0f0f0f00000000,4,[0, 1, 3, 4]) := mkSlice (w:=32) p9_B p14_B p14_L (by decide +kernel)
theorem p9_S17 : SliceN p9_R p9_T (0xf0f0f0f000000000f0f0f0f0,4,[0, 1, 3, 4]) := mkSlice (w:=4) p9_B p19_B p19_L (by decide +kernel)
def p9_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1, 2, 3, 4, 5]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4, 5]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0, 1, 3, 4, 5]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0, 1, 3, 4, 5]),(0x55005500550055005500550055005500,4,[1, 2, 4, 5]),(0x33333333333333333333333333333333,5,[0, 2, 3, 4, 5]),(0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0, 1, 2, 4, 5]),(0x33330000333300003333000033330000,4,[0, 2, 3, 5]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0, 1, 2, 4, 5]),(0xffff0000ffff0000ffff0000ffff0000,5,[0, 1, 2, 3, 5]),(0xffff0000ffff0000ffff0000ffff,5,[0, 1, 2, 3, 5]),(0xffffffff00000000ffffffff00000000,5,[0, 1, 2, 3, 4]),(0xffffffff00000000ffffffff,5,[0, 1, 2, 3, 4]),(0xaa00aa00aa00aa00aa00aa00aa00aa,4,[1, 2, 4, 5]),(0xcccc0000cccc0000cccc0000cccc,4,[0, 2, 3, 5]),(0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4, 5]),(0xf0f0f0f000000000f0f0f0f00000000,4,[0, 1, 3, 4]),(0xf0f0f0f000000000f0f0f0f0,4,[0, 1, 3, 4])]
theorem p9_Y : ∀ s ∈ p9_Z, SliceN p9_R p9_T s := by
  unfold p9_Z
  simp only [List.forall_mem_cons]
  exact ⟨p9_S0,p9_S1,p9_S2,p9_S3,p9_S4,p9_S5,p9_S6,p9_S7,p9_S8,p9_S9,p9_S10,p9_S11,p9_S12,p9_S13,p9_S14,p9_S15,p9_S16,p9_S17,by simp⟩
noncomputable def p9_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2,dC 0x3,dC 0x4,dC 0x5,dC 0x6,dC 0x7,dC 0x8,dC 0x9,dC 0xa,dC 0xb,dC 0xc,dC 0xd,dC 0xe,dC 0xf,dC 0x10,dC 0x11,dC 0x12]
def p9_P : List (Nat × Nat) := [(6,7),(3,7),(40,42),(20,21),(7,13),(7,14),(24,28),(14,39),(3,35),(20,28),(5,7),(14,28),(5,21),(16,21),(14,46),(4,28),(2,35),(19,35),(52,53),(34,42),(40,56),(49,53),(49,57),(34,35),(14,30),(49,51),(24,56),(7,22),(35,50),(44,46),(14,15),(21,22),(22,23),(13,15),(25,57),(4,7),(26,30),(50,51),(7,11),(25,28),(11,15),(41,57),(20,30),(18,30),(34,46),(38,46),(6,30),(22,30),(6,15),(4,21),(7,38),(37,53),(19,21),(1,7),(19,51),(5,23),(7,37),(1,35),(7,19),(1,21),(14,42),(3,39),(13,21),(11,35),(2,42),(3,51)]
noncomputable def p9_K : List CutV := p9_C.map (mkCut p9_Z)
theorem p9_W : ∀ c ∈ p9_K, CutP p9_R p9_T c := cutsGood p9_Y (by decide +kernel)
theorem p9_Q : p9_P.all (sepOK p9_T) = true := by decide +kernel
def p9_D4 : List StD := []
theorem p9_I4 : LevelN p9_R p9_T 4 p9_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p9_D5 : List StD := [
([w6,w1,w2,w24,w4,w5],dL 0x0,dS 0x1211100f020e0d0c0b0a05090807040603,dH 0x756f6aff746c6aff736f6cff726aff7170ff71706cff6b65ff6f6e65ff6d6c65ff6b65ff6a6966ff6766ff6766ff68ff676665),
([w7,w0,w2,w3,w25,w5],dL 0x0,dS 0x5161513010c0a170402071b1e1a03,dH 0x716eff6d6cff736e6cff7269ff716eff6a69ff706bff6f6e6bff6d6c6bff6a69ff68ff6665ff6665ff6765ff6665),
([w8,w0,w2,w3,w26,w5],dL 0x0,dS 0x1801071a0b0d03170a160204,dH 0x6b6aff6968ff6b6aff6766ff6766ff6e66ff706fff6b6aff6968ff6e66ff6d6cff6b6aff6968ff6766ff65),
([w9,w1,w2,w27,w4,w5],dL 0x0,dS 0x90f151a05180d1906140401250703,dH 0x716cff6a69ff6a69ff737266ff716cff6a69ff706fff6d6cff6a69ff6766ff6e6bff6d6c6bff6a6968ff6766ff65),
([w10,w0,w1,w3,w4,w28],dL 0x0,dS 0x100d1b1a010f1318170a0b0315251607,dH 0x726fff6c6bff74736bff726fff7169ff6a69ff706f6dff6e6dff6c6bff6a69ff6665ff68ff6665ff6765ff6665),
([w11,w0,w1,w3,w4,w29],dL 0x0,dS 0xa140907041f011629021a0318,dH 0x6f6eff6f6eff7170ff6f6e66ff6766ff6766ff6d6bff6d6bff6c6bff6766ff6a68ff6a68ff6968ff6766ff65),
([w12,w0,w1,w30,w3,w4],dL 0x0,dS 0x4190d0a0702220b1f01,dH 0x6d6cff6a69ff6a69ff6d6c67ff6867ff6a69ff6e65ff6665ff6a69ff6e65ff6d6cff6bff6a69ff6867ff6665),
([w13,w0,w1,w3,w31,w4],dL 0x0,dS 0x1a032e0a02071f370f090b0104,dH 0x6d6cff6f6eff6d6cff7170ff6d6cff6f6eff6665ff6d6c65ff6b65ff6665ff6a68ff6968ff6968ff67ff6665),
([w14,w0,w2,w32,w3,w5],dL 0x0,dS 0x180f0914030b29021f01,dH 0x6d6cff6a69ff6a69ff6d6c67ff6867ff6a69ff6e65ff6665ff6a69ff6e65ff6d6cff6bff6a69ff6867ff6665),
([w15,w0,w2,w3,w33,w5],dL 0x0,dS 0xb0f0903051614131f0e07340c0d020104,dH 0x7572ff74736fff72716fff706bff706bff706f6bff6e65ff6665ff6d65ff6c6b65ff6a68ff6968ff6968ff67ff6665),
([w16,w1,w2,w34,w4,w5],dL 0x0,dS 0x180509340d130116021a03,dH 0x6c6bff6a69ff6a69ff6867ff6867ff6f69ff6e65ff6665ff6665ff686765ff6dff6c6bff6a69ff6867ff6665),
([w17,w1,w2,w35,w4,w5],dL 0x0,dS 0x8070537090d040116021a03,dH 0x6d6cff706c69ff6a69ff6867ff6867ff6f67ff6e65ff6665ff6a69ff686765ff6d6cff6bff6a69ff6867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p9_C5x0 : levelOK p9_T p9_K p9_P 4 (p9_D4.map Prod.fst) ((p9_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p9_I5 : LevelN p9_R p9_T 5 p9_D5 := levelStep p9_B p9_W p9_Q p9_I4 (chunks 64 p9_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p9_C5x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p9_D6p0 : List StD := [
([w0,w1,w2,w24,w4,w5],dL 0x8007006001,dS 0x160f090d15140c0b0a13020706050403,dH 0x717004ff6f6c03ff6f0403ff74737269ff717004ff6f6c03ff676502ff6e650402ff6d6c650302ff6a696765ff6b6601ff686601ff686601ff6a696601ff68676665),
([w36,w0,w1,w2,w4,w5],dL 0x9,dS 0x161b1a19090f0d150218070b040314170a01,dH 0x7571706fff7672716cff706f6e6cff75716b69ff74736f69ff6e6c6b69ff72716d65ff706f6a65ff6e6d6c65ff6b6a6965ff676601ff686601ff676601ff686601ff67666501),
([w0,w1,w2,w3,w25,w5],dL 0x600a005,dS 0x160f15091b190d141e01170a021d071c1a0403,dH 0x757102ff6d6c01ff700201ff77767369ff757102ff6d6c01ff74736503ff727102ff706c01ff6f6b6965ff6a6601ff6e660201ff6d6c6601ff6b6a6966ff68676665),
([w37,w0,w1,w2,w3,w5],dL 0xb,dS 0x161b14090f1f170a0218070b19030d041501,dH 0x7372706fff7673726cff706f6e6cff75726b69ff746f6b69ff6e6c6b69ff73726d65ff71706f65ff6e6d6c65ff6b696765ff686601ff686601ff686601ff6a696601ff68676665),
([w6,w18,w1,w2,w3,w4,w5],dL 0x0,dS 0x1b090f1d18020e0b13190d140a04071e0301,dH 0x76746cff6b6aff6b6aff757470ff7170ff6b6aff7674ff6d6c66ff6b6aff6766ff757472ff73726cff726aff7170ff6fff6e69ff6d6c69ff6b6a69ff68ff6766ff65),
([w7,w18,w0,w2,w3,w4,w5],dL 0x0,dS 0xd0f090b050207011b0c15170a1e0413031a,dH 0x6d6cff6b6aff766cff757470ff6d6cff6b6aff6867ff766c67ff6b6a67ff7170ff757473ff736cff73726aff7170ff6fff6eff6d6c66ff6b6a66ff6966ff686766ff65),
([w8,w0,w19,w2,w3,w4,w5],dL 0x0,dS 0x150914031e18011b230c0d0b170a16021a04,dH 0x766e6cff6a69ff6d6cff6867ff6867ff6a6967ff75ff726cff747269ff737267ff6f6eff6d6cff6a69ff7170ff7170ff6f6e6bff6d6c6bff6a69ff6867ff66ff65),
([w9,w20,w1,w2,w3,w4,w5],dL 0x0,dS 0x1513021a0b040f09190d140a25070301,dH 0x746bff6a69ff6a69ff6e6d67ff746bff6a69ff7170ff6c6bff6a69ff6867ff736f6dff6c6bff6f69ff72ff71706fff6e6dff6c6bff6a69ff6867ff66ff65),
([w0,w1,w2,w27,w4,w5],dL 0x11007004001,dS 0xf27091b190d141a0a25072618050603,dH 0x727104ff6c0403ff6e6c03ff740402ff736a02ff6e6c6a0302ff72716765ff706f6d65ff6e6d6c65ff6b6a6765ff686601ff696601ff686601ff686601ff67666501),
([w38,w0,w1,w2,w4,w5],dL 0x9,dS 0x161b1a19090f0d1502180705040314170a01,dH 0x7571706fff7672716cff706f6e6cff75716b69ff74736f69ff6e6c6b69ff72716d65ff706f6a65ff6e6d6c65ff6b6a6965ff676601ff686601ff676601ff686601ff67666501),
([w0,w1,w2,w3,w4,w28],dL 0x400c005,dS 0x15091b1a190d142501170a1607180b1303,dH 0x747302ff6b0201ff6f6b01ff690302ff75706903ff6c6b01ff747302ff72717065ff6f6b01ff6e696765ff6d660201ff686601ff6c6b6601ff6a696866ff68676665),
([w39,w0,w1,w2,w3,w4],dL 0xd,dS 0x1a19140d151f170a070402031b0b09180f01,dH 0x7473726fff73726e6cff706f6e6cff76757269ff746f6b69ff6e6c6b69ff73726d65ff71706f65ff6e6c6765ff6d6b6965ff6a6601ff686601ff6c686601ff6b6a6966ff68676665),
([w10,w20,w0,w1,w3,w4,w5],dL 0x0,dS 0x190d02270b0301091b15170a2518260716,dH 0x6e6dff6b6aff7574ff6e6dff757470ff71706aff6e6dff6867ff6b6a67ff7170ff736dff757473ff73726aff7170ff6fff6e6d66ff6cff6b6a66ff6966ff686766ff65),
([w11,w0,w1,w21,w3,w4,w5],dL 0x0,dS 0x1b0d0a140b07251f04010f09152a2902161a0318,dH 0x786d6bff6e6dff7675ff726dff77ff767572ff7466ff6766ff6766ff737266ff6e6dff6c6bff716fff706fff6766ff6e6d69ff6c6b69ff6a69ff68ff6766ff65),
([w0,w40,w2,w3,w4,w5],dL 0xe006002005,dS 0x1b160f090d15171a0a02071f0b0403,dH 0x73706f6eff0401ff0401ff72717069ff6f6e6a69ff6d6b01ff676503ff6c6503ff6b670301ff6a696765ff0201ff0201ff686601ff69660201ff68676665),
([w41,w0,w2,w3,w4,w5],dL 0x10002,dS 0x1b160f090d15072b0214211f181a0b0301,dH 0x75727170ff73726e6cff71706e6cff7473726dff71706f6dff6f6e6d6cff696501ff6b6501ff6a6501ff696501ff676602ff686602ff676602ff676602ff66650201),
([w0,w1,w42,w3,w4,w5],dL 0xe004002005,dS 0x1516091b1a190d170b0207141803,dH 0x72706f6cff0401ff6b6701ff716803ff696803ff69670301ff706f6a65ff6e6d6c65ff6b6701ff6a696865ff0201ff0201ff67660201ff0201ff66650201),
([w43,w0,w1,w3,w4,w5],dL 0x3002,dS 0x152d091b1a190d032c0b0a131f0416020701,dH 0x76747370ff7574736cff7571706cff74736f6dff7271706dff6f6e6d6cff6b6501ff696501ff6a6501ff696501ff686602ff676602ff676602ff676602ff66650201),
([w0,w1,w2,w3,w44,w5],dL 0xe002005,dS 0x160f152e091b1a190d170b0207140103,dH 0x72706f6cff0301ff6b6701ff74736f68ff726c6968ff716701ff706f6a65ff6e6d6c65ff6b6701ff6a696865ff0201ff0201ff67660201ff0201ff66650201),
([w45,w0,w1,w2,w3,w5],dL 0xa007,dS 0x161b2f0b090f17260a020719031a0d1f1504,dH 0x706e01ff7672716cff706e01ff75737169ff746e01ff736d6c69ff72716f65ff706e01ff6f6d6c65ff6a696765ff686602ff6e680201ff6d6c6866ff6b6a6966ff68676665),
([w0,w1,w2,w3,w46,w4],dL 0xe002005,dS 0x15160f171a190d091b30020a07010b0403,dH 0x756f6e6dff0301ff726a01ff756f6b69ff74736d69ff726a01ff71706f65ff6e6d6765ff6c6a01ff6b696765ff0201ff0201ff6a660201ff69660201ff68676665),
([w47,w0,w1,w2,w3,w4],dL 0xc007,dS 0x2e1a190d151707131402160b1b03091f0f11,dH 0x716e01ff73726d6cff766e01ff75747269ff716e01ff6d6c6b69ff73726f65ff716e01ff706c6765ff6f6b6965ff6a6602ff6e680201ff6d6c6866ff6b6a6966ff68676665),
([w0,w1,w48,w3,w4,w5],dL 0x400800a00e002,dS 0x1609150d14170a0207180b0403,dH 0x6f6e03ff6c6b02ff6d0302ff71706905ff6f6e03ff6c6b02ff676504ff6e650403ff6d6b02ff6a696765ff686601ff686601ff6c6b660201ff6a696866ff68676665),
([w49,w0,w1,w3,w4,w5],dL 0x0,dS 0xb1b14191f0416090f2a0d170a1a0302260701,dH 0x766f6e6dff706f6c6bff756e6d6bff77766f69ff746d6a69ff756b6a69ff706f6765ff746d6765ff736c6b65ff726a6965ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w0,w1,w2,w50,w4,w5],dL 0x7,dS 0x161b19141a090f2a15170a02260706050403,dH 0x7574706eff6d6c01ff736c01ff76717069ff746e6b69ff766d6c69ff75706765ff74726e65ff73726c65ff6b696765ff71706a66ff6f6e6866ff6d6c6866ff6b6a6966ff68676665),
([w0,w1,w2,w51,w4,w5],dL 0x9,dS 0x161b1a1914090f0d15170a02180701050403,dH 0x75706f6eff6d6c01ff726c01ff76717069ff6f6e6b69ff6d6c01ff75706765ff74736e65ff726c01ff6b696765ff71706a66ff6f6e6866ff6d6c6601ff6b6a6966ff68676665),
([w0,w52,w2,w3,w4,w5],dL 0x10,dS 0x1b14162a1a090f210d0c1f170a010218070b03,dH 0x7774716eff72716c6bff766f6e6bff75727167ff746e6967ff6c6b6967ff666501ff736501ff666501ff666501ff72716a68ff706f6e68ff6d6c6b68ff6a696867ff666501),
([w53,w0,w2,w3,w4,w5],dL 0x6,dS 0x1b16090f151f17181a0d140a02070b010304,dH 0x7673726dff74736c6bff726d6c6bff75747369ff726d6a69ff6c6b6a69ff74736f65ff726d6765ff71706b65ff6f6a6965ff686601ff6e6d6601ff6c6b6866ff6a696866ff68676665),
([w0,w54,w2,w3,w4,w5],dL 0x1100c00600e002,dS 0x1b09151a0c14170a0207180b0403,dH 0x727104ff6b0402ff6d6b02ff71690504ff706e6a69ff6c6b02ff676503ff6f6e6503ff6d6b02ff6a696765ff686601ff686601ff6c6b660201ff6a696866ff68676665),
([w55,w0,w2,w3,w4,w5],dL 0x0,dS 0x14150f1f180723091a0d0c170a16020b130301,dH 0x7671706dff71706c6bff776e6d6bff75706a69ff766d6a69ff726c6b69ff75706765ff6e6d6765ff746c6b65ff73726965ff71706866ff6f6e6d66ff6c6b6866ff6a696866ff68676665),
([w0,w1,w2,w56,w4,w5],dL 0x7,dS 0x341619141a230f0d15170a02180706051303,dH 0x71706f6eff6d6c01ff76736e6cff75717069ff6f6e6b69ff756d6c69ff71706765ff74726e65ff73726c65ff6b696765ff71706866ff6f6e6866ff6d6c6866ff6b6a6966ff68676665),
([w0,w1,w2,w57,w4,w5],dL 0x9,dS 0x161b1a1914090f0d15170a02180701050403,dH 0x75706f6eff6d6c01ff726c01ff76717069ff6f6e6b69ff6d6c01ff75706765ff74736e65ff726c01ff6b696765ff71706a66ff6f6e6866ff6d6c6601ff6b6a6966ff68676665),
([w0,w1,w58,w3,w4,w5],dL 0x3,dS 0x16231a191413090f0d151f170a0207010b0403,dH 0x76706f6eff71706c6bff736f6e6bff776901ff6a6901ff6a6901ff76706765ff75746e65ff736b6765ff6a6901ff72717066ff6f6e6866ff6d6c6b66ff6a6901ff68676665),
([w59,w0,w1,w3,w4,w5],dL 0x4,dS 0x1a191b1f170416090d150a140b0302010718,dH 0x746f6e6dff746f6c6bff6e6d6c6bff746f6a69ff76756d69ff6c6b6a69ff746f6765ff716e6d65ff73726b65ff716a6965ff706f6601ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w60,w1,w2,w3,w4,w5],dL 0x1200300f010001,dS 0xf0915190d141f0a021807010b0403,dH 0x710503ff737205ff706f03ff7372690504ff716f03ff6e6c6b69ff676502ff706f650302ff6e6c6765ff6b696765ff6a6601ff686601ff6d6c6601ff6b6a6966ff68676665),
([w61,w1,w2,w3,w4,w5],dL 0x0,dS 0x16151b141a0e0f09190d1f0a17251802011e040b,dH 0x7776716fff72716d6cff75706f6cff78727169ff776f6b69ff6d6c6b69ff76716765ff74706f65ff756c6765ff74736965ff72716a66ff706f6866ff6e6d6c66ff6b6a6966ff68676665),
([w0,w1,w2,w3,w62,w5],dL 0xa,dS 0x1b1914251a090f0d151f170a161807010b041e,dH 0x706f01ff72716d6cff706f01ff72716b69ff706f01ff6d6c6b69ff77716765ff76736f65ff756c6765ff74736965ff72716a66ff706f6866ff6e6d6c66ff6b6a6966ff68676665),
([w0,w1,w2,w63,w3,w5],dL 0xb,dS 0x161b1419090f1f170a0d15021807010b0403,dH 0x72716f6eff6d6c01ff6d6c01ff76727169ff6f6e6b69ff6d6c01ff75716765ff746e6765ff736c6501ff6b696765ff72716a66ff706f6e66ff6d6c6866ff6b6a6966ff68676665),
([w0,w1,w2,w3,w4,w64],dL 0xc,dS 0x1b19141e16090f0d151f170a021825011a0403,dH 0x777101ff727101ff75706f6cff727101ff706f6b69ff6d6c6b69ff777101ff766f6765ff756c6765ff74736965ff72716866ff706f6866ff6e6d6c66ff6b6a6966ff68676665),
([w0,w1,w65,w2,w3,w4],dL 0xd,dS 0x1a19141b0d151f170a020718090f010b0403,dH 0x7472716eff72716d6cff6f6e6d6cff736901ff6a6901ff6c6a6901ff76757165ff746e6765ff6d6c6765ff73696765ff72716866ff706f6e66ff6d6c6b66ff6b6a6966ff68676665),
([w0,w1,w2,w3,w66,w4],dL 0xd00f010005007,dS 0x150f190d091b140a021807010b0403,dH 0x6e0504ff6c0401ff6d0501ff737004ff726e6905ff6d6c01ff7170650403ff6f6e6765ff6d6c01ff6b696765ff686602ff6a6602ff6c660201ff6b6a6966ff68676665),
([w67,w0,w1,w2,w3,w4],dL 0x0,dS 0x151a1f171807190d30140216221b0309010f04,dH 0x71706f6eff77706d6cff726f6e6cff76717069ff76746e69ff6d6c6b69ff71706765ff75746e65ff73726c65ff6b696765ff71706a66ff6f6e6866ff6d6c6866ff6b6a6966ff68676665),
([w0,w1,w2,w3,w68,w5],dL 0xa,dS 0x1629221b192f1e090f0d151f170a021807011a0403,dH 0x706f01ff72716d6cff706f01ff79727169ff78706f69ff6d6c6b69ff77767165ff756f6765ff746c6765ff736b6965ff72716a66ff706f6e66ff6e6d6c66ff6b6a6966ff68676665),
([w0,w1,w2,w3,w69,w5],dL 0xb,dS 0x161b1914090f0d151f170a021807010b0403,dH 0x706f01ff72716d6cff706f01ff76727169ff706f01ff6d6c6b69ff75716765ff746f6501ff736c6765ff6b696765ff72716a66ff706f6866ff6e6d6c66ff6b6a6966ff68676665),
([w70,w1,w2,w3,w4,w5],dL 0x2,dS 0x30160f152e091b190d2214170b021a071f180104,dH 0x75737270ff7873726dff71706e6dff77767269ff75706b69ff746d6b69ff73726c6aff71706c6aff6f6e6d6aff6c6b6a69ff676501ff666501ff686501ff676501ff666501),
([w71,w1,w2,w3,w4,w5],dL 0x1,dS 0x160f15091b1a190d141f0a021807010b0403,dH 0x7473726fff73726e6cff706f6e6cff76757269ff746f6b69ff6e6c6b69ff73726765ff71706f65ff6e6c6765ff6b696765ff6a6601ff686601ff6d6c6601ff6b6a6966ff68676665),
([w72,w1,w2,w3,w4,w5],dL 0x5010008001,dS 0x160f1b19141e151f170a021807011a0403,dH 0x726f02ff6d6c04ff710402ff75747369ff726f02ff6d6c6b69ff73650302ff726f6765ff716c6765ff706b6965ff6a6601ff6f686601ff6e6d6c66ff6b6a6966ff68676665),
([w73,w1,w2,w3,w4,w5],dL 0x2,dS 0x160f2a091b190d22140a021a071f1801040b,dH 0x74737270ff73726e6dff71706e6dff7675726aff74706c6aff6e6d6c6aff73726b65ff71706b65ff6f6e6d65ff6c6b6a65ff686601ff676601ff696601ff686601ff67666501),
([w0,w1,w74,w3,w4,w5],dL 0xf008004010,dS 0x16090f2a151f170a021807011a0403,dH 0x403ff72716d6cff0403ff736902ff6b0302ff6b6902ff0301ff676501ff676501ff6b69650201ff72716a66ff706f6866ff6e6d6c66ff6b6a6966ff68676665),
([w75,w0,w1,w3,w4,w5],dL 0x3,dS 0x341b090f191f17041e160d140a1a0b02180701,dH 0x7776746dff75746c6bff736d6c6bff76746a69ff736d6a69ff6f6c6b69ff75746765ff73706d65ff72716b65ff706f6965ff6e6601ff6d686601ff6c6b6866ff6a696866ff68676665),
([w0,w1,w2,w76,w4,w5],dL 0xa00f00e,dS 0x160f091b190d0a1405021a071f180104,dH 0x302ff6e6d01ff030201ff74737169ff6f0302ff6e6d01ff72716c6aff706f6c6aff6e6d01ff6c6b6a69ff676501ff666501ff686501ff676501ff666501),
([w77,w0,w1,w2,w4,w5],dL 0x7,dS 0x16221b191e090f2a1804100207141a0317010a1f,dH 0x7672716eff7873726cff716e6d6cff77767269ff756e6a69ff746d6c69ff73727065ff716f6e65ff706d6c65ff6f6a6965ff686601ff6e6b6601ff6d6c6866ff6b6a6966ff68676665),
([w0,w1,w2,w3,w4,w78],dL 0xf010008,dS 0x16090f0d191f170a010218070b,dH 0x301ff706f6b6aff0301ff71706f66ff0301ff6b6a6866ff0201ff6e650201ff0201ff0201ff706f6967ff6e6d01ff6c6b6a67ff69686766ff650201),
([w79,w0,w1,w2,w3,w4],dL 0xc010,dS 0x1434191e2a151f170a0218071a1b0309010f13,dH 0x7776726fff75726e6cff706f6e6cff6b6901ff6b6901ff746901ff73726765ff71706f65ff6e6d6c65ff6b6901ff6a6602ff686602ff686602ff6a690201ff68676665),
([w0,w1,w30,w3,w4,w5],dL 0xd008003,dS 0x16191413230f0d151f170a0207010b041e,dH 0x6e0302ff706c03ff6f6e02ff756901ff6a0201ff6a6901ff676502ff746e6502ff736b6765ff6a6901ff72717066ff6f6e6866ff6d6c6b66ff6a6901ff68676665),
([w80,w0,w1,w3,w4,w5],dL 0x4,dS 0x1a191b1f170416090d150a140b0302010718,dH 0x746f6e6dff746f6c6bff6e6d6c6bff746f6a69ff76756d69ff6c6b6a69ff746f6765ff716e6d65ff73726b65ff716a6965ff706f6601ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w0,w1,w2,w3,w26,w5],dL 0xa012006,dS 0x16221a121b0d151f170a021807010b,dH 0x6d0302ff706f02ff6e6d03ff736f6702ff6e6d6967ff6b6a6967ff716501ff716501ff726501ff716501ff706f6866ff6e6d6866ff6c6b6a66ff69686766ff666501),
([w81,w0,w1,w2,w3,w5],dL 0xb,dS 0x161b14090f1f170a0218070b19030d041501,dH 0x7372706fff7673726cff706f6e6cff75726b69ff746f6b69ff6e6c6b69ff73726d65ff71706f65ff6e6d6c65ff6b696765ff686601ff686601ff686601ff6a696601ff68676665),
([w12,w0,w19,w1,w2,w3,w4],dL 0x0,dS 0x12171409030418190d0a0702220b0f1f01,dH 0x6e6dff6b6aff6b6aff6e6d68ff6968ff6b6aff75726dff747372ff726aff71ff7065ff6665ff6b6aff7065ff6f65ff6e6dff6cff6b6aff6968ff67ff6665),
([w13,w0,w1,w2,w22,w3,w4],dL 0x0,dS 0x150d141a031f1b23370a30090f02070b0104,dH 0x7675ff76756fff74ff6968ff6968ff6f68ff7372ff6d6cff73726fff6968ff6665ff7165ff706f65ff6968ff6665ff6e6bff6d6c6bff6aff6968ff67ff6665),
([w0,w1,w2,w3,w82,w5],dL 0x1200300b005007,dS 0xf15091b190d140a021807010b0403,dH 0x700503ff6d0501ff6c0301ff7370690504ff726e03ff6d6c01ff71706765ff6f6e6503ff6d6c01ff6b696765ff6a6602ff686602ff6c660201ff6b6a6966ff68676665),
([w83,w0,w1,w2,w3,w5],dL 0x0,dS 0x161b0b1f17180f092e0a290719031a0d011504,dH 0x71706f6eff7771706cff77736e6cff76757069ff6f6e6a69ff756d6c69ff72717065ff74736e65ff726d6c65ff6a696765ff71706866ff6f6e6866ff6d6c6866ff6b6a6966ff68676665),
([w0,w1,w2,w3,w4,w84],dL 0xc,dS 0x292e221b1a1925090f0d151f1714161807010b0403,dH 0x767101ff727101ff706f6d6cff72716b69ff79706f69ff786c6b69ff77767165ff75746f65ff6d6c6765ff73696765ff72716e66ff706f6866ff6e6d6c66ff6b6a6966ff68676665),
([w0,w1,w2,w3,w85,w4],dL 0xd,dS 0x1a191b140d15090f1f170a021807010b0403,dH 0x746f01ff7372716cff706f01ff72716b69ff706f6901ff6d6c6b69ff76757165ff746f6765ff736c6765ff6b696765ff72716866ff706f6a66ff6e6d6c66ff6b6a6966ff68676665)]
set_option maxHeartbeats 0 in
noncomputable def p9_D6p1 : List StD := [
([w86,w1,w2,w3,w4,w5],dL 0x2,dS 0xf152917091b1a190d2e0b0a02161f180103041e,dH 0x77747370ff74736f6dff71706f6dff78736c6bff77706c6bff76756d6bff74736e65ff72717065ff6f6e6d65ff6c6b6765ff696601ff686601ff6a6601ff696601ff68676665),
([w87,w1,w2,w3,w4,w5],dL 0x1,dS 0x160f15091b1a190d141f0a021807010b0403,dH 0x7473726fff73726e6cff706f6e6cff76757269ff746f6b69ff6e6c6b69ff73726765ff71706f65ff6e6c6765ff6b696765ff6a6601ff686601ff6d6c6601ff6b6a6966ff68676665),
([w0,w2,w32,w3,w4,w5],dL 0xb011010,dS 0x1a090f042a0c1f170a0b0301021825,dH 0x6e0302ff727102ff6e6b03ff6a0201ff736901ff6a6901ff72716502ff6f6e6765ff6c6b6765ff6a6901ff72716866ff706f6e66ff6d6c6b66ff6a6901ff68676665),
([w88,w0,w2,w3,w4,w5],dL 0x6,dS 0x1b16090f151f17181a0d140a02070b010304,dH 0x7673726dff74736c6bff726d6c6bff75747369ff726d6a69ff6c6b6a69ff74736f65ff726d6765ff71706b65ff6f6a6965ff686601ff6e6d6601ff6c6b6866ff6a696866ff68676665),
([w0,w1,w2,w3,w4,w29],dL 0xc00f004,dS 0xd34291a1416090f2a151f170a02010b0403,dH 0x760302ff706f03ff756d02ff716901ff710201ff746901ff676502ff736d6502ff726a6765ff716901ff706f6866ff6e6d6866ff6c6b6a66ff696601ff68676665),
([w89,w0,w1,w2,w3,w4],dL 0xd,dS 0x1a19140d151f170a070402031b0b09180f01,dH 0x7473726fff73726e6cff706f6e6cff76757269ff746f6b69ff6e6c6b69ff73726d65ff71706f65ff6e6c6765ff6d6b6965ff6a6601ff686601ff6c686601ff6b6a6966ff68676665),
([w14,w0,w1,w21,w2,w3,w5],dL 0x0,dS 0x34100a070d18040f0914290219030b1f01,dH 0x6e6dff6e6d6aff6b6aff75716dff747371ff72ff6867ff6867ff6867ff7167ff7065ff6665ff7065ff6f65ff6867ff6e6dff6cff6b6aff69ff6867ff6665),
([w15,w0,w1,w2,w23,w3,w5],dL 0x0,dS 0x1b090a16131f152a0e0734142e0d19020b030104,dH 0x7877ff787771ff76ff756fff6d6cff75716fff6867ff6867ff7167ff6867ff7465ff7365ff727165ff706f65ff6665ff6e6bff6d6c6bff6aff69ff6867ff6665),
([w90,w1,w2,w3,w4,w5],dL 0x5003011001,dS 0x1b1a1914250f0d151f170a161807010b0403,dH 0x767102ff6c0402ff73706f6cff6b6902ff6f690302ff6d6c6b69ff76716765ff75746f65ff736c6765ff72696765ff716a6601ff706f6866ff6e6d6c66ff6b6a6966ff68676665),
([w91,w1,w2,w3,w4,w5],dL 0x2,dS 0x160f152909231a190d140a0e1f18020103040b,dH 0x7573726fff73726e6dff706f6e6dff77767269ff756f6c69ff746e6d69ff73726765ff71706f65ff6e6d6765ff6c696765ff6a6601ff686601ff6b6601ff6a696601ff68676665),
([w0,w92,w2,w3,w4,w5],dL 0xc012008006,dS 0x1a230f0d151f170a161807010b0403,dH 0x40302ff710403ff706f02ff72716b69ff706f02ff6d6c6b69ff676501ff736501ff676501ff69676501ff72716a66ff706f6866ff6e6d6c66ff6b6a6966ff68676665),
([w93,w0,w2,w3,w4,w5],dL 0x10,dS 0x37150f1f171825091a0d190a1416020b040301,dH 0x7776706dff75706c6bff6e6d6c6bff75706a69ff766d6a69ff716c6b69ff75727065ff6e6d6765ff74736b65ff72716965ff70686601ff6f6e6d66ff6c6b6866ff6a696866ff68676665),
([w0,w1,w2,w94,w4,w5],dL 0xc01200e,dS 0x91a190d0a1402161f18010b0403,dH 0x302ff030201ff6e6d01ff6c0302ff6c6b02ff6d0201ff720302ff71706f65ff6e6d01ff6c6b6765ff696601ff686601ff6a6601ff696601ff68676665),
([w95,w0,w1,w2,w4,w5],dL 0x7,dS 0x291a19252318040f0d151607140b0317010a1f,dH 0x73706f6eff73706d6cff776f6e6cff73706a69ff76756e69ff746c6a69ff73727065ff716f6e65ff726d6c65ff716a6965ff70686601ff6f6e6b66ff6d6c6866ff6b6a6966ff68676665),
([w0,w1,w2,w3,w96,w5],dL 0xf003011,dS 0x1a1914090f0d151f170a02010b0403,dH 0x6e0301ff706f01ff6e6d03ff70690201ff0201ff0201ff670301ff73726d65ff716a6765ff0201ff706f01ff6e6d6866ff6c6b6a66ff690201ff68676665),
([w97,w0,w1,w2,w3,w5],dL 0xa003,dS 0x370b142513230f1f170a160719031a0d011504,dH 0x77716f6eff6d6c01ff6d6c01ff76727169ff756e6a69ff746c01ff73727165ff706f6e65ff6d6c01ff6a696765ff686602ff686602ff6c660201ff6b6a6966ff68676665),
([w1,w2,w3,w34,w4,w5],dL 0x900200f,dS 0x1f160f092a182e1a0d010414170b020307,dH 0x716d01ff706b02ff6b0201ff73726903ff716d01ff756b02ff74737265ff716d01ff706b02ff6f696765ff686601ff6e6d6601ff6c6b6866ff6a696866ff68676665),
([w98,w1,w2,w3,w4,w5],dL 0x1,dS 0x160f15091b1a190d141f0a021807010b0403,dH 0x7473726fff73726e6cff706f6e6cff76757269ff746f6b69ff6e6c6b69ff73726765ff71706f65ff6e6c6765ff6b696765ff6a6601ff686601ff6d6c6601ff6b6a6966ff68676665),
([w0,w2,w3,w33,w4,w5],dL 0x1000b00e,dS 0x340d300f090c0b16032e04061401021807,dH 0x757002ff6f6d03ff740302ff736901ff700201ff6d690301ff72716e65ff706502ff6f6e6d65ff6c6901ff686601ff6b6601ff6b6601ff6a696601ff68676665),
([w99,w0,w2,w3,w4,w5],dL 0x6,dS 0x1b16090f151f17181a0d140a02070b010304,dH 0x7673726dff74736c6bff726d6c6bff75747369ff726d6a69ff6c6b6a69ff74736f65ff726d6765ff71706b65ff6f6a6965ff686601ff6e6d6601ff6c6b6866ff6a696866ff68676665),
([w16,w0,w1,w2,w23,w4,w5],dL 0x0,dS 0xf1b1005300a0709340d1716021a031301,dH 0x6d6cff757470ff73ff6a69ff6a69ff6f69ff7267ff6867ff717067ff6a6967ff6665ff6665ff7065ff6f69ff6665ff6eff6d6cff6bff6a69ff6867ff6665),
([w17,w0,w1,w2,w22,w4,w5],dL 0x0,dS 0xf10152e0508140737090d1716021a030401,dH 0x6e6dff76ff757470ff6a69ff6a69ff737069ff7267ff6867ff6867ff6a6967ff716d65ff6665ff7065ff6f69ff6665ff6e6dff6cff6bff6a69ff6867ff6665),
([w1,w2,w3,w35,w4,w5],dL 0x9012002,dS 0x1f1615181709231a190d0104300a0b020307,dH 0x717002ff730201ff6c6b01ff700302ff6e6d6903ff766b01ff75706502ff746d6765ff736b01ff72696765ff71706866ff6f6e6d66ff6c6b01ff6a696866ff68676665),
([w100,w1,w2,w3,w4,w5],dL 0x1,dS 0x160f15091b1a190d141f0a021807010b0403,dH 0x7473726fff73726e6cff706f6e6cff76757269ff746f6b69ff6e6c6b69ff73726765ff71706f65ff6e6c6765ff6b696765ff6a6601ff686601ff6d6c6601ff6b6a6966ff68676665),
([w0,w1,w3,w31,w4,w5],dL 0x300d00e,dS 0x3709190d021a072e18060a010b0403,dH 0x737202ff720302ff6f6d03ff6c0201ff6c6901ff6d690301ff726502ff71706e65ff6f6e6d65ff6c6901ff6b6601ff686601ff6b6601ff6a696601ff68676665),
([w101,w0,w1,w3,w4,w5],dL 0x4,dS 0x1a191b1f170416090d150a140b0302010718,dH 0x746f6e6dff746f6c6bff6e6d6c6bff746f6a69ff76756d69ff6c6b6a69ff746f6765ff716e6d65ff73726b65ff716a6965ff706f6601ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w0,w1,w2,w102,w4,w5],dL 0x1100c00800a009,dS 0x14091b0d15170a02180701050403,dH 0x6f0402ff6c0401ff6e0201ff70690504ff6f6e02ff6d6c01ff676503ff6e650302ff726c01ff6b696765ff71706a66ff6f6e6866ff6d6c6601ff6b6a6966ff68676665),
([w103,w0,w1,w2,w4,w5],dL 0x0,dS 0x151b19051807370f34101602141a0317040a01,dH 0x71706f6eff71706d6cff776e6d6cff76747069ff756e6a69ff746d6c69ff73717065ff6f6e6765ff73726c65ff6a696765ff71706866ff6f6e6b66ff6d6c6866ff6b6a6966ff68676665),
([w0,w104,w2,w3,w4,w5],dL 0x10,dS 0x3714341a16090f2a0c1f170a021807010b1303,dH 0x7771706fff72716d6cff76756f6cff73727169ff706f6b69ff6d6c6b69ff676501ff74706f65ff6d6c6765ff73696765ff72716866ff706f6866ff6e6d6c66ff6b6a6966ff68676665),
([w0,w105,w2,w3,w4,w5],dL 0x6,dS 0x1b161a14090f0d151f170a021807010b0403,dH 0x7671706fff72716d6cff73706f6cff75727169ff706f6b69ff6d6c6b69ff676501ff746f6501ff736c6765ff6b696765ff72716a66ff706f6866ff6e6d6c66ff6b6a6966ff68676665),
([w0,w1,w106,w3,w4,w5],dL 0x3,dS 0x343716141a230f0d191f170a022607010b0403,dH 0x7772716fff76716d6cff74706f6cff756901ff6b6901ff6d6c6b69ff72716765ff73706f65ff746c6765ff736b6965ff72716a66ff706f6866ff6e6d6c66ff6b6a6966ff68676665),
([w0,w1,w107,w3,w4,w5],dL 0x4,dS 0x161a1914091b0d151f170a021807010b0403,dH 0x7271706fff72716d6cff73706f6cff76716901ff706f6b69ff6d6c6b69ff72716765ff75746f65ff736c6765ff6b696765ff72716a66ff706f6866ff6e6d6c66ff6b6a6966ff68676665)]
noncomputable def p9_D6 : List StD := p9_D6p0 ++ p9_D6p1
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p9_C6x0 : levelOK p9_T p9_K p9_P 5 (p9_D5.map Prod.fst) ((p9_D6.drop (0*64)).take 64) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p9_C6x1 : levelOK p9_T p9_K p9_P 5 (p9_D5.map Prod.fst) ((p9_D6.drop (1*64)).take 64) = true := by decide +kernel
theorem p9_I6 : LevelN p9_R p9_T 6 p9_D6 := levelStep p9_B p9_W p9_Q p9_I5 (chunks 64 p9_D6 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p9_C6x0
  · exact p9_C6x1
  ))
set_option maxHeartbeats 0 in
noncomputable def p9_D7 : List StD := [
([w18,w0,w1,w2,w3,w4,w5],dL 0xd00c008005004003002001,dS 0x160f150a1914031e130d170420090201,dH 0x726b06ff716a05ff6b0605ff74736766ff726b06ff716a05ff6d6706ff706b06ff6f0605ff6e6d06ff6c6901ff6b0601ff6a0501ff696601ff680601ff67080701ff0601ff0501ff66040301ff0201ff6501),
([w0,w1,w108,w2,w3,w4,w5],dL 0xc00d00f00e003002004006001,dS 0x160f1b150a071922141a09210d1f1702180b0120,dH 0x756c07ff746a06ff6a0706ff78776e69ff756c07ff746a06ff76090804ff750704ff740604ff7369050403ff6f6e6702ff726f6c67ff71706a67ff6f696702ff01ff6e686601ff6d6c6601ff6b6a6601ff69686601ff02ff6766650201),
([w8,w0,w1,w2,w3,w4,w5],dL 0xd00c00f008005004003002001,dS 0xf02150a191e03180124230d171604,dH 0x716807ff706705ff670705ff73726966ff716807ff706705ff6d6907ff6f6807ff670705ff6e6d07ff6c6b01ff680701ff670501ff6c6b01ff6a0701ff69090801ff68070601ff670501ff66040301ff0201ff6501),
([w9,w0,w1,w2,w3,w4,w5],dL 0xd00c00800e005004003001002,dS 0x1609150a1a0b1304240f19142501,dH 0x706807ff6f6706ff670706ff72716966ff706807ff6f6706ff6e6d07ff6e6d07ff670706ff6e6d07ff6c6b01ff680701ff670601ff6b6601ff6a0701ff69090801ff680701ff67060501ff66040301ff0201ff6501),
([w20,w0,w1,w2,w3,w4,w5],dL 0x1100b00a005002006010001,dS 0xf0a1b1a1914072509261728180d0b01,dH 0x726c08ff6c0805ff6f6a05ff746c08ff6d6708ff730805ff726c08ff71706766ff6f6a05ff6e6d08ff6c0801ff6b6801ff6a0501ff690801ff686601ff0801ff67070601ff0501ff0401ff66030201ff6501),
([w0,w1,w2,w109,w3,w4,w5],dL 0x1200a00b00e010002006004001,dS 0x150f290a1b1a19141613090d1f170228010b0403,dH 0x746e09ff6b0906ff716b06ff740904ff78080704ff710604ff77706e6aff706d6a02ff76756b6aff01ff746e6765ff73726d65ff716b6765ff65050403ff706a6765ff6f6e6601ff6d686601ff6c6b6601ff02ff6a69660201ff68676665),
([w11,w0,w1,w2,w3,w4,w5],dL 0x1201100b00a005002006010001,dS 0xf1b19031425070e0401092a171a18,dH 0x726909ff670905ff6f6705ff736909ff6d6809ff670905ff726909ff71706866ff6f6705ff6e6d09ff690901ff6b6a01ff670501ff6c0901ff6b6a01ff69090801ff68070601ff670501ff0401ff66030201ff6501),
([w6,w0,w1,w2,w3,w4,w5],dL 0x1100b00a00e005001006010002,dS 0x1b1a0d141602260e180f190a1e01,dH 0x726909ff670906ff6f6706ff6e6d09ff6e6d09ff670906ff726909ff71706866ff6f6706ff6e6d09ff690901ff6c6a01ff670601ff6b0901ff6a6601ff690901ff68080701ff67060501ff0401ff66030201ff6501),
([w110,w0,w1,w2,w3,w4,w5],dL 0x900d00c00b00a002004003006010001,dS 0x160f091a190a14030706180401232a29221f,dH 0x74726968ff71700bff71700bff76756967ff726e6867ff71700bff746f6966ff73726866ff71700bff6f6e6766ff6c6a01ff6b6a01ff6d0b01ff6c6a01ff6b6a01ff690a0901ff68080701ff0601ff67050401ff66030201ff6501),
([w0,w1,w2,w3,w111,w4,w5],dL 0xc00d00a00b00300401000600e002005,dS 0xa160f15091b1a190d170b020701061f03,dH 0x7271706dff0b0a01ff090801ff0301ff0301ff7501ff74737069ff726d6a69ff070601ff0301ff71706b65ff6f6e6d65ff050401ff6c0301ff6b6a6965ff0201ff0201ff6801ff67660201ff0201ff66650201),
([w112,w0,w1,w2,w3,w4,w5],dL 0xe001,dS 0x160f15091b1a190d0a140b020307311f1701,dH 0x7473726fff6e6d02ff6e6d02ff76757269ff746f6b69ff6e6d02ff73726c6aff71706f6aff6e6d02ff6c6b6a69ff0201ff0201ff68670201ff0201ff0201ff0201ff0201ff6602ff0201ff0201ff6501),
([w113,w0,w1,w2,w3,w4,w5],dL 0x9005002,dS 0x160f15091b1a190d170b02030731010a1f,dH 0x7372716eff0302ff0302ff75747169ff736e6b69ff0302ff72716c6aff706f6e6aff6d0302ff6c6b6a69ff0201ff0201ff68670201ff0201ff0201ff0201ff0201ff6602ff0201ff0201ff6501),
([w114,w0,w1,w2,w3,w4,w5],dL 0xd00c00500400300f001,dS 0xf0215190a0b1c1801230d17161a04,dH 0x717002ff6f6805ff680502ff73726a67ff717002ff6f6805ff6e6602ff6e6602ff660502ff6e6602ff6c6b01ff6d0201ff680501ff6c6b01ff660201ff6a070601ff6902ff680501ff67040301ff660201ff6501),
([w0,w1,w2,w3,w4,w115,w5],dL 0xc00d00300400800a00b00e002,dS 0x15160f092a0d141c170a022607210b0403,dH 0x73090801ff717004ff7504ff6d6c02ff6f0201ff6f0402ff74737269ff070601ff717004ff6d6c02ff676505ff650501ff70650504ff6f6c02ff6b696765ff6a6601ff03ff6e660301ff6d6c660201ff6b6a6966ff68676665),
([w116,w0,w1,w2,w3,w4,w5],dL 0xd00c005004003008001,dS 0x14160f19150a1a0332172604090d020b01,dH 0x727102ff706c05ff750502ff74736967ff727102ff706c05ff6e6602ff6f6602ff660502ff6e6602ff6b6a01ff6d0201ff6c0501ff6b6a01ff660201ff69070601ff6802ff0501ff67040301ff660201ff6501),
([w117,w0,w1,w2,w3,w4,w5],dL 0xd00c00e00500400300f002,dS 0x160f2a0d141a0b320118031b0a0704,dH 0x717002ff6f6706ff670602ff73726866ff717002ff6f6706ff6d6902ff6e6902ff670602ff6d6902ff6b6a01ff6c0201ff670601ff6b6a01ff690201ff68080701ff05ff67060501ff66040301ff0201ff6501),
([w118,w0,w1,w2,w3,w4,w5],dL 0xb00a005012006010001,dS 0x1b0f19031402330401092a17161a13,dH 0x737204ff680504ff6f6805ff6e6704ff6e6704ff670504ff737204ff71706966ff6f6805ff6e6704ff6d0401ff6c6b01ff680501ff670401ff6c6b01ff6a04ff69070601ff680501ff670401ff66030201ff6501),
([w0,w1,w2,w3,w4,w5,w119],dL 0xa00b01100c01000600d00e002,dS 0xf1509231a190d1433170a0207180b1303,dH 0x7506ff70090801ff737206ff6b0201ff6b0602ff6e6b02ff690701ff72690706ff746f6a69ff6c6b02ff050401ff73726765ff71706f65ff6e6b02ff6a696765ff03ff6d660301ff686601ff6c6b660201ff6a696866ff68676665),
([w120,w0,w1,w2,w3,w4,w5],dL 0xb00a005011006010001,dS 0xa0f1b1a19140711171318090d020b01,dH 0x737204ff740504ff6f6c05ff73726704ff6e6704ff670504ff737204ff71706866ff6f6c05ff6e6704ff6d0401ff6b6a01ff6c0501ff670401ff6b6a01ff6904ff68070601ff0501ff670401ff66030201ff6501),
([w121,w0,w1,w2,w3,w4,w5],dL 0xb00a00e005012006010002,dS 0x1623091a190a021107010415140313,dH 0x727104ff670604ff6e6706ff736b04ff6d6b04ff670604ff727104ff706f6866ff6e6706ff6d6b04ff6c0401ff6a6901ff670601ff6b0401ff6a6901ff05ff68080701ff67060501ff0401ff66030201ff6501),
([w0,w122,w1,w2,w3,w4,w5],dL 0x11008009007010001002006,dS 0x35192e0b090f040d151f170a161807031a01,dH 0x6f0807ff727108ff6f6e07ff6a6808ff6f0807ff6a6808ff710801ff750701ff676601ff760801ff710801ff750701ff74060501ff0401ff7301ff72716965ff706f6e65ff6d6c6b65ff6a696865ff676601ff65030201),
([w0,w1,w2,w123,w3,w4,w5],dL 0x700901200300600f004002010001,dS 0x1b35090f0d151f170a021825010b041e,dH 0x6f0805ff727108ff706f05ff740802ff6f0502ff6d0a0902ff7271690807ff706f05ff6d6c6b69ff06ff676502ff6f650502ff676502ff04ff73650402ff72716a66ff706f6866ff6e6d6c66ff030201ff6b6a6966ff68676665),
([w124,w0,w1,w2,w3,w4,w5],dL 0x12011008009007010001002006,dS 0x19360f0d151f1716071e0b0914031801,dH 0x690907ff726909ff717007ff726909ff700907ff6d6c09ff690901ff740701ff6b6a01ff730901ff726909ff717007ff6f6e6865ff6d6c09ff6b6a01ff69090801ff0701ff68060501ff0401ff6701ff6665030201),
([w125,w0,w1,w2,w3,w4,w5],dL 0x1100f008009007006001002010,dS 0x1b36090f151f1725021a030d0a0b0401,dH 0x690908ff727109ff706908ff72716c09ff690908ff6d6c09ff740901ff690801ff6b6a01ff730901ff727109ff706908ff6f6e6865ff6d6c09ff6b6a01ff0901ff69080701ff68060501ff0401ff6701ff6665030201),
([w0,w126,w1,w2,w3,w4,w5],dL 0xd00c00800400300e006,dS 0x160915170a051a0b0f1914250304181f,dH 0x726b05ff717002ff6b0502ff74736c69ff726b05ff717002ff6e6d01ff6b0501ff6f0201ff6e6d01ff6c070601ff6b0501ff6a02ff69040301ff6801ff666502ff676502ff666502ff666502ff650201ff650201),
([w0,w1,w2,w3,w127,w4,w5],dL 0xc00d00300400f010006005007,dS 0x300f0915162e0d0b051402180701220403,dH 0x726f05ff090801ff6f0501ff756c01ff6f0501ff03ff74737169ff726f05ff71070601ff706c01ff676504ff6f650504ff6e04ff6d6c0301ff6b696765ff6a6602ff686602ff660201ff6c660201ff6b6a6966ff68676665),
([w128,w0,w1,w2,w3,w4,w5],dL 0xd00c008004003005006,dS 0xd160f150a1722192b031e1f180914020b0104,dH 0x747005ff737202ff770502ff76756a68ff747005ff737202ff716d01ff700501ff6f0201ff6e6d01ff6b6502ff660502ff6c6502ff6b6502ff660201ff6a070601ff0501ff6902ff68040301ff6701ff66650201),
([w129,w0,w1,w2,w3,w4,w5],dL 0xd00c00f00800400300e010,dS 0x30160f0d142e2b0b1a1f18041b150a070301,dH 0x736906ff767102ff690602ff75746a67ff736906ff727102ff6f6e01ff690601ff700201ff6f6e01ff6c6502ff690602ff6d6502ff6c6502ff6b0201ff6a080701ff69060501ff6802ff67040301ff6601ff650201),
([w0,w130,w1,w2,w3,w4,w5],dL 0xb00d00c010009007004003001002006,dS 0x160c3730251a090f0d151f170a021807030b21,dH 0x6f6e0bff71706c6bff6f6e0bff77717068ff6f6e0bff6c6b6a68ff676601ff760b01ff676601ff676601ff750a0901ff0801ff74070601ff73050401ff7201ff71706965ff6f6e6965ff6d6c6b65ff6a696865ff676601ff65030201),
([w0,w1,w2,w3,w4,w131,w5],dL 0xc00d00700900300400200100f010008,dS 0xd16030c090f191f170a010218071a,dH 0xb0a01ff0301ff7301ff6f6e6b6aff090801ff0301ff726f6e66ff070601ff0301ff6b6a6866ff0201ff7101ff70650201ff0201ff0201ff6f6e6967ff050401ff6d0301ff6c6b6a67ff69686766ff650201),
([w132,w0,w1,w2,w3,w4,w5],dL 0xf006,dS 0x16381a090f150d1f170a021807190304,dH 0x6f6e02ff71706c6bff6f6e02ff74717068ff6f6e02ff6c6b6a68ff0201ff73720201ff0201ff0201ff71706965ff6f6e02ff6d6c6b65ff6a696865ff0201ff0201ff6702ff0201ff0201ff6601ff650201),
([w133,w0,w1,w2,w3,w4,w5],dL 0xb008010,dS 0x1638090f191f170a0218070d1a01,dH 0x302ff706f6c6bff0302ff72706f68ff0302ff6c6b6a68ff0201ff71030201ff0201ff0201ff706f6965ff6e0302ff6d6c6b65ff6a696865ff0201ff0201ff6702ff0201ff0201ff6601ff650201),
([w0,w19,w1,w2,w3,w4,w5],dL 0x8009007012001002006,dS 0x16391922091403231b040d151f170a0102070b18,dH 0x6d0704ff706b04ff6e6d07ff786704ff680704ff686704ff770401ff760701ff756601ff680401ff7404ff0701ff73060501ff0401ff7201ff71706965ff6f6e6d65ff6c6b6a65ff69686765ff666501ff65030201),
([w0,w1,w2,w3,w4,w5,w134],dL 0xf00700901100d002010001,dS 0x1b371416391e090f0d151f170a021807011a0403,dH 0x7805ff700802ff777105ff6c070602ff727105ff76706f6cff690502ff75727169ff706f6b69ff6d6c6b69ff04ff74650402ff676502ff676502ff736502ff66030201ff72716a66ff706f6866ff6e6d6c66ff6b6a6966ff68676665),
([w13,w0,w1,w2,w3,w4,w5],dL 0x8009007011001002006,dS 0x163a231b0d1f1707031a091930020b0104,dH 0x6a0704ff726904ff716a07ff756804ff680704ff6e6804ff740401ff6a0701ff6d6c01ff680401ff737204ff716a07ff706f6965ff6e6804ff6d6c01ff6b04ff6a0701ff69060501ff680401ff6701ff6665030201),
([w7,w0,w1,w2,w3,w4,w5],dL 0xf008009007012001002010,dS 0x3a220f090d1f0a070b151716031301,dH 0x6a0804ff717004ff6f6a08ff6c6804ff680804ff6c6804ff730401ff6a0801ff726b01ff680401ff717004ff6f6a08ff6e6d6965ff6c6804ff6b6601ff07ff6a080701ff69060501ff680401ff6701ff6665030201),
([w0,w1,w135,w2,w3,w4,w5],dL 0x1100b00a00601000e004,dS 0x270f0a07091b1a190d171416021e131f010b0403,dH 0x747307ff730702ff6f6e02ff770701ff6d6c01ff780201ff770701ff71060501ff7602ff7501ff74736765ff72717065ff6f6e02ff6d6c01ff6b040301ff6a6602ff686602ff696602ff660201ff690201ff68676665),
([w0,w1,w2,w3,w136,w4,w5],dL 0xa00b012003004010006005007,dS 0x227091b190d1a2e0a291807010b0403,dH 0x727107ff720701ff090801ff6d0701ff6d6c01ff05ff71690706ff6b6906ff7406ff736c0501ff72716765ff706f6e65ff6e040301ff6d6c01ff6b696765ff6a6602ff686602ff6a0201ff6c660201ff6b6a6966ff68676665),
([w137,w0,w1,w2,w3,w4,w5],dL 0x1100b00a006010005004,dS 0xf292c091b1a19141707251f040d0a020b0118,dH 0x747307ff740702ff706f02ff770701ff766d01ff750201ff747307ff72716a67ff706f02ff6e6d01ff660702ff6b6502ff6c6502ff660201ff6b6502ff0701ff6a060501ff6902ff6801ff67040301ff66650201),
([w138,w0,w1,w2,w3,w4,w5],dL 0x1201100b00a00601000e003,dS 0x2c091a190a2e02161f18041b1514070301,dH 0x746a08ff6a0802ff717002ff6a0801ff6f6e01ff750201ff746a08ff73726966ff717002ff6f6e01ff6a0802ff6b6502ff6d6502ff6c0201ff6b6502ff6a080701ff69060501ff6802ff6701ff66040301ff650201),
([w0,w1,w21,w2,w3,w4,w5],dL 0x1100900700f001002004,dS 0x1b3b290d071a13090f2a151f170a02010b0403,dH 0x770704ff706f07ff6d6a04ff6f0701ff760401ff756901ff0701ff7404ff6a060501ff7301ff676504ff726504ff676504ff670401ff0401ff71706f66ff6e6d6866ff6c6b6a66ff696601ff66030201ff68676665),
([w0,w1,w2,w3,w4,w139,w5],dL 0x12007009008002003001,dS 0x3415023b1a1425090f0d191f170a161807010b0403,dH 0x720702ff796f04ff7804ff72716d6cff74060502ff706f04ff6b6902ff7702ff760402ff6b6902ff676504ff650402ff75706f65ff746c6765ff736902ff72716a66ff6a030201ff706f6866ff6e6d6c66ff6b6a6966ff68676665),
([w15,w0,w1,w2,w3,w4,w5],dL 0x11009007008001002004,dS 0x3c1a092a151f170716030f0d2e020b0104,dH 0x6b0704ff736b07ff716904ff6b0701ff750401ff6e6d01ff670704ff746704ff6c6704ff670401ff736b07ff727104ff706f6965ff6e6d01ff6c6704ff6b0701ff6a04ff69060501ff6801ff670401ff6665030201),
([w10,w0,w1,w2,w3,w4,w5],dL 0x1201100900700f001002003,dS 0x3c2909190d1f0a02031b1517071a2601,dH 0x6b0804ff726b08ff717004ff6b0801ff740401ff736d01ff670804ff6c6704ff6c6704ff670401ff726b08ff717004ff6f6e6965ff6d6601ff6c6704ff6b080701ff6a04ff69060501ff6801ff670401ff6665030201),
([w0,w1,w140,w2,w3,w4,w5],dL 0xd00300b00a009007006010001002004,dS 0x3d342e161a19141e091b0d151f170a070213010b0403,dH 0x72710bff72710bff74706f6cff7a0b01ff6b6a01ff6b6a01ff0a01ff79090801ff78070601ff7701ff72716765ff76756f65ff746c6765ff6b6a01ff73050401ff72716966ff706f6866ff6e6d6c66ff6b6a01ff69030201ff68676665),
([w0,w1,w2,w3,w4,w5,w141],dL 0xa00b007009010006002001012003011,dS 0x9023d1a19140f0d151f170a16010b0403,dH 0x7501ff0b0a01ff0301ff090801ff0301ff706e6d6aff7401ff73690201ff0201ff0201ff070601ff0301ff72716d65ff706a6765ff0201ff050401ff6f0301ff6e6d6866ff6c6b6a66ff690201ff68676665),
([w142,w0,w1,w2,w3,w4,w5],dL 0x12004,dS 0x3e161a19141b090d151f170a010b030f0213,dH 0x717002ff717002ff726f6e6bff76750201ff0201ff0201ff717002ff74736e68ff726b6968ff0201ff717002ff6f6e6a65ff6d6c6b65ff0201ff6a696865ff6702ff0201ff0201ff6601ff0201ff650201),
([w143,w0,w1,w2,w3,w4,w5],dL 0xd011003,dS 0x3e1a19140f0d151f170a0b0403091601,dH 0x302ff0302ff716f6e6bff74030201ff0201ff0201ff0302ff73726e68ff716b6a68ff0201ff700302ff6f6e6965ff6d6c6b65ff0201ff6a696865ff6702ff0201ff0201ff6601ff0201ff650201),
([w0,w1,w2,w23,w3,w4,w5],dL 0xd00c00400300f00e009,dS 0x343f1b150a160f090d142e1a1f021807010b0403,dH 0x787003ff726e01ff770301ff76070601ff7503ff7401ff73727169ff706903ff6f6e01ff69050401ff676503ff6d6503ff650301ff0301ff6b696765ff6a6602ff686602ff6c0201ff0201ff6b6a6966ff68676665),
([w0,w1,w2,w3,w4,w144,w5],dL 0xc00d003004008005,dS 0xd143f160f091a19302a151f170a021807010b0403,dH 0x74060501ff726f02ff7902ff6d6c01ff7801ff770201ff76757469ff6b040301ff726f02ff6d6c01ff676502ff670201ff73726f65ff716c01ff6b696765ff6a6601ff686601ff706f6866ff6e6d6c66ff6b6a6966ff68676665),
([w14,w0,w1,w2,w3,w4,w5],dL 0xd00c00400300800e009,dS 0x341016090d170a1a0b180f151429031f01,dH 0x757103ff706f01ff740301ff73726b68ff716803ff706f01ff6d6703ff6e6703ff670301ff6d6703ff6c6502ff650302ff660201ff6c6502ff650302ff6b070601ff6a03ff6901ff68050401ff670301ff66650201),
([w17,w0,w1,w2,w3,w4,w5],dL 0xd00c00400300f005007,dS 0x100f0215192e140b18370d0a161a0401,dH 0x717003ff6e6b01ff740301ff73726b68ff717003ff6f6e01ff6d6703ff6d6703ff670301ff6d6703ff6c6502ff660302ff650201ff6c6502ff660302ff6b070601ff6a03ff6901ff68050401ff670301ff66650201),
([w0,w1,w2,w22,w3,w4,w5],dL 0xb00a01200d00601000e009,dS 0x37400f151416091a190d0a301f021807010b0403,dH 0x787205ff770501ff706d01ff7605ff75080701ff7401ff730605ff6b6906ff690601ff0601ff726505ff71706f65ff6e6d01ff65040301ff6b696765ff6a6602ff686602ff6c0201ff0201ff6b6a6966ff68676665),
([w0,w1,w2,w3,w4,w5,w145],dL 0xa00b011010006005,dS 0x90a40162e1a19230f0d151f1714021807010b0403,dH 0x7904ff70060501ff727104ff7801ff770401ff6d6c01ff6b0401ff76727169ff706f6b69ff756c01ff67030201ff72716765ff74736f65ff6d6c01ff6b696765ff6a6601ff72716a66ff706f6866ff6e6d6c66ff6b6a6966ff68676665),
([w12,w0,w1,w2,w3,w4,w5],dL 0xb00a01100601000e009,dS 0x374116091a0d171402040f190a07221f01,dH 0x757205ff740501ff6f6e01ff736805ff6d6805ff680501ff726705ff71706a67ff6f6e01ff6d6805ff650502ff6c6502ff660201ff650502ff6c6502ff6b05ff6a070601ff6901ff680501ff67040301ff66650201),
([w16,w0,w1,w2,w3,w4,w5],dL 0xb00a012006010005007,dS 0x411b0f1903300a02093414161a1301,dH 0x727105ff730501ff6d6a01ff6c6805ff6c6805ff680501ff727105ff706f6a67ff6e6d01ff6c6805ff660502ff666502ff650201ff680502ff666502ff6b05ff6a070601ff6901ff680501ff67040301ff66650201),
([w0,w1,w2,w3,w146,w4,w5],dL 0x900701200f00100200b,dS 0x121b15161a14090f190d131f170a021807010b0403,dH 0x790501ff7805ff7701ff737205ff717001ff6d070601ff766905ff690501ff760501ff6d6c6b69ff676504ff750401ff750401ff746c6765ff6b696765ff73726a66ff717001ff6f030201ff6e6d6c66ff6b6a6966ff68676665),
([w0,w1,w2,w3,w4,w5,w147],dL 0x700901100c00800200a001,dS 0x90d12373414231b2a151f170a021807010b0403,dH 0x7805ff7702ff760502ff080702ff757105ff746f02ff6b0602ff71690605ff746f02ff6d6c6b69ff670402ff676504ff6f650402ff736c6765ff6b696765ff68030201ff72716a66ff706f6866ff6e6d6c66ff6b6a6966ff68676665),
([w148,w0,w1,w2,w3,w4,w5],dL 0x900701100f00100200b,dS 0x42341a090f152a1f17020b031b0d0a070401,dH 0x760501ff737205ff757001ff73726705ff670501ff6d6705ff6c0504ff740401ff6c6b04ff670504ff737205ff717001ff6f6e6865ff6d6705ff6c6b04ff6a05ff6901ff68070601ff670501ff0401ff6665030201),
([w149,w0,w1,w2,w3,w4,w5],dL 0x900701200800100200a,dS 0x4237161b230d191f1702070b091514031801,dH 0x760501ff757205ff717001ff746c05ff6d0501ff6d6c05ff670504ff670401ff6b6704ff670504ff737205ff717001ff6f6e6865ff6d6c05ff6b6704ff6a05ff6901ff68070601ff0501ff670401ff6665030201)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p9_C7x0 : levelOK p9_T p9_K p9_P 6 (p9_D6.map Prod.fst) ((p9_D7.drop (0*64)).take 64) = true := by decide +kernel
theorem p9_I7 : LevelN p9_R p9_T 7 p9_D7 := levelStep p9_B p9_W p9_Q p9_I6 (chunks 64 p9_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p9_C7x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p9_D8 : List StD := [
([w0,w1,w2,w3,w4,w5],dL 0x0,dS 0x161b1a1914090f0d151f170a021807010b0403,dH 0x7671706fff72716d6cff73706f6cff77727169ff706f6b69ff6d6c6b69ff76716765ff75746f65ff736c6765ff6b696765ff72716a66ff706f6866ff6e6d6c66ff6b6a6966ff68676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p9_C8x0 : levelOK p9_T p9_K p9_P 7 (p9_D7.map Prod.fst) ((p9_D8.drop (0*64)).take 64) = true := by decide +kernel
theorem p9_I8 : LevelN p9_R p9_T 8 p9_D8 := levelStep p9_B p9_W p9_Q p9_I7 (chunks 64 p9_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p9_C8x0
  ))
theorem p9_L : LowN p9_R p9_T 9 := lowSearch p9_B p9_I8 (by decide +kernel)
def ptopT : Nat := 0xffffccc0f0f0c0c0ff00cc0080008000
def ptopR : List Nat := [0, 1, 2, 3, 4, 5, 6]
def ptopE : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,40,56),(5,10,42),(6,6,70)]
theorem ptopB : baseOK ptopT ptopR ptopE = true := by decide +kernel
theorem ptopS0 : SliceN ptopR ptopT (0x55555555555555555555555555555555,7,[1, 2, 3, 4, 5, 6]) := mkSlice (w:=0) ptopB p2_B p2_L (by decide +kernel)
theorem ptopS1 : SliceN ptopR ptopT (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,9,[1, 2, 3, 4, 5, 6]) := mkSlice (w:=1) ptopB p9_B p9_L (by decide +kernel)
def ptopZ : List SliceD := [(0x55555555555555555555555555555555,7,[1, 2, 3, 4, 5, 6]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,9,[1, 2, 3, 4, 5, 6])]
theorem ptopY : ∀ s ∈ ptopZ, SliceN ptopR ptopT s := by
  unfold ptopZ
  simp only [List.forall_mem_cons]
  exact ⟨ptopS0,ptopS1,by simp⟩
noncomputable def ptopC : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2]
def ptopP : List (Nat × Nat) := []
noncomputable def ptopK : List CutV := ptopC.map (mkCut ptopZ)
theorem ptopW : ∀ c ∈ ptopK, CutP ptopR ptopT c := cutsGood ptopY (by decide +kernel)
theorem ptopQ : ptopP.all (sepOK ptopT) = true := by decide +kernel
def ptopD8 : List StD := []
theorem ptopI8 : LevelN ptopR ptopT 8 ptopD8 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def ptopD9 : List StD := [
([w0,w1,w2,w3,w4,w5,w150],dL 0x2001,dS 0x0,dH 0x2ff02ff02ff02ff02ff02ff02ff02ff02ff02ff02ff02ff02ff02ff02ff02ff02ff02ff02ff02ff0201)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ptopC9x0 : levelOK ptopT ptopK ptopP 8 (ptopD8.map Prod.fst) ((ptopD9.drop (0*64)).take 64) = true := by decide +kernel
theorem ptopI9 : LevelN ptopR ptopT 9 ptopD9 := levelStep ptopB ptopW ptopQ ptopI8 (chunks 64 ptopD9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact ptopC9x0
  ))
theorem ptopL : LowN ptopR ptopT 10 := lowSearch ptopB ptopI9 (by decide +kernel)

def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W ptopT
theorem graph_proper : proper graph := (baseOK_ok ptopB).prop
def sample (r : Row) (i : Fin 7) : Bool := bit r (theInputs.getD i.val zero)
theorem inList : List.ofFn (fun i : Fin 7 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←inList,List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem inTable : ∀ r : Row, bit r graph = target (sample r) := by decide +kernel
theorem inEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]
  rfl
theorem physicalSigned (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x)=target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok ptopB
  have goalEq : (execute C.gates theInputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    exact (inEval C legal C.output r).trans ((computes (sample r)).trans (inTable r).symm)
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [goalEq] at out
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W ptopT) = false
    have := b.plain
    unfold plainWord at this
    simpa using this
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r,s,hd,iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem excludes : Impossible true graph 9 theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := ptopL q bank built hit
  omega
theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 10 ≤ t := by
  intro t h
  obtain ⟨C,legal,hs,correct⟩ := h
  obtain ⟨k,hk,run⟩ := physicalSigned C legal correct
  have hc : C.gates.countP (fun q => !isNot q) ≤ C.gates.length := List.countP_le_length
  have hs' : C.gates.length ≤ t := hs
  by_contra hlt
  exact excludes k (by omega) run

end PEqualNP.Outside.V_meta_104737__k10_aux

theorem PEqualNP.Outside.V_meta_104737__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281327522013731123610191537322885120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281327522013731123610191537322885120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_104737__k10_aux.upper, PEqualNP.Outside.V_meta_104737__k10_aux.lower⟩
