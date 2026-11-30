import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_108356__k10_aux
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

def target (x : Fin 7 → Bool) : Bool := (340282365732515575372135232019797901312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def wit : Circuit := ⟨[⟨GateOp.or, [1, 6]⟩, ⟨GateOp.and, [3, 5]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.and, [0, 9]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.or, [8, 6]⟩, ⟨GateOp.and, [9, 5]⟩, ⟨GateOp.and, [13, 7]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [14, 15]⟩], 16⟩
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
def w0 : Nat := dw 0xff00ff00ff00ff00
def w1 : Nat := dw 0xaaaaaaaaaaaaaaaa
def w2 : Nat := dw 0xf0f0f0f0f0f0f0f0
def w3 : Nat := dw 0xffff0000ffff0000
def w4 : Nat := dw 0xcccccccccccccccc
def w5 : Nat := dw 0xffffffff00000000
def w6 : Nat := dw 0xffffffffcccccccc
def w7 : Nat := dw 0xfff0fff0fff0fff0
def w8 : Nat := dw 0xffffffffff00ff00
def w9 : Nat := 0xffffffffffffffff0000000000000000
def w10 : Nat := 0xffffffffffffffffcccccccccccccccc
def w11 : Nat := dw 0xff000000ff000000
def w12 : Nat := dw 0xffffffff55005500
def w13 : Nat := dw 0x5500550055005500
def w14 : Nat := dw 0xffffff00ffffff00
def w15 : Nat := dw 0xc0ccccc0c0ccccc
def w16 : Nat := dw 0xf00ff000f00ff00
def w17 : Nat := dw 0xccccc0c0ccccc0c0
def w18 : Nat := dw 0xff00f000ff00f000
def w19 : Nat := dw 0xf0f00000f0f00000
def w20 : Nat := dw 0xfffff0f0fffff0f0
def w21 : Nat := dw 0xf0f00000f0f0
def w22 : Nat := dw 0xf0f00000f0f0000
def w23 : Nat := dw 0xaaaa0000aaaa0000
def w24 : Nat := dw 0x3333000033330000
def w25 : Nat := dw 0xffff5500ffff5500
def w26 : Nat := dw 0xffffffffeeeeeeee
def w27 : Nat := dw 0xf0f0f0f0c0c0c0c
def w28 : Nat := dw 0x3330333033303330
def w29 : Nat := dw 0xffff0000ff00
def w30 : Nat := dw 0xffff00005500
def w31 : Nat := dw 0xfff0fff0ccc0ccc0
def w32 : Nat := dw 0xffffaaaaffffaaaa
def w33 : Nat := dw 0xffffffffaaaaaaaa
def w34 : Nat := dw 0xcccccccc
def w35 : Nat := dw 0xff00ff00000000
def w36 : Nat := dw 0xffaaaaaaffaaaaaa
def w37 : Nat := dw 0xfff0f0f0fff0f0f0
def w38 : Nat := dw 0x5555550055555500
def w39 : Nat := dw 0xf0f0f000f0f0f00
def w40 : Nat := dw 0xff000000ff00
def w41 : Nat := dw 0xff000000ff0000
def w42 : Nat := 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0
def w43 : Nat := 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c
def p5_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def p5_R : List Nat := [0, 1, 2]
def p5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem p5_B : baseOK p5_T p5_R p5_E = true := by decide +kernel
def p5_Z : List SliceD := []
theorem p5_Y : ∀ s ∈ p5_Z, SliceN p5_R p5_T s := by intro s h; cases h
noncomputable def p5_C : List (Nat × List (Nat × Nat × Nat)) := []
def p5_P : List (Nat × Nat) := [(4,6),(4,5),(1,3),(2,3),(2,6),(1,5)]
noncomputable def p5_K : List CutV := p5_C.map (mkCut p5_Z)
theorem p5_W : ∀ c ∈ p5_K, CutP p5_R p5_T c := cutsGood p5_Y (by decide +kernel)
theorem p5_Q : p5_P.all (sepOK p5_T) = true := by decide +kernel
def p5_D2 : List StD := []
theorem p5_I2 : LevelN p5_R p5_T 2 p5_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p5_D3 : List StD := [
([w1,w4,w2],dL 0x0,dS 0x60504030201,dH 0x6a696765ff6a696866ff68676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p5_C3x0 : levelOK p5_T p5_K p5_P 2 (p5_D2.map Prod.fst) ((p5_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p5_I3 : LevelN p5_R p5_T 3 p5_D3 := levelStep p5_B p5_W p5_Q p5_I2 (chunks 64 p5_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p5_C3x0
  ))
theorem p5_L : LowN p5_R p5_T 4 := lowSearch p5_B p5_I3 (by decide +kernel)
def p4_T : Nat := 0xec80ec80ec80ec80ec80ec80ec80ec80
def p4_R : List Nat := [0, 1, 2, 3]
def p4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
theorem p4_B : baseOK p4_T p4_R p4_E = true := by decide +kernel
theorem p4_S0 : SliceN p4_R p4_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := mkSlice (w:=1) p4_B p5_B p5_L (by decide +kernel)
def p4_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1, 2, 3])]
theorem p4_Y : ∀ s ∈ p4_Z, SliceN p4_R p4_T s := by
  unfold p4_Z
  simp only [List.forall_mem_cons]
  exact ⟨p4_S0,by simp⟩
noncomputable def p4_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p4_P : List (Nat × Nat) := [(8,10),(12,13),(5,7),(6,7)]
noncomputable def p4_K : List CutV := p4_C.map (mkCut p4_Z)
theorem p4_W : ∀ c ∈ p4_K, CutP p4_R p4_T c := cutsGood p4_Y (by decide +kernel)
theorem p4_Q : p4_P.all (sepOK p4_T) = true := by decide +kernel
def p4_D3 : List StD := []
theorem p4_I3 : LevelN p4_R p4_T 3 p4_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p4_D4 : List StD := [
([w1,w4,w2,w0],dL 0x1,dS 0x4030201,dH 0x1ff01ff01ff01ff01ff68676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p4_C4x0 : levelOK p4_T p4_K p4_P 3 (p4_D3.map Prod.fst) ((p4_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p4_I4 : LevelN p4_R p4_T 4 p4_D4 := levelStep p4_B p4_W p4_Q p4_I3 (chunks 64 p4_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p4_C4x0
  ))
theorem p4_L : LowN p4_R p4_T 5 := lowSearch p4_B p4_I4 (by decide +kernel)
def p6_T : Nat := 0xfc80fc80fc80fc80fc80fc80fc80fc80
def p6_R : List Nat := [0, 1, 2, 3]
def p6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
theorem p6_B : baseOK p6_T p6_R p6_E = true := by decide +kernel
theorem p6_S0 : SliceN p6_R p6_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := mkSlice (w:=1) p6_B p5_B p5_L (by decide +kernel)
def p6_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1, 2, 3])]
theorem p6_Y : ∀ s ∈ p6_Z, SliceN p6_R p6_T s := by
  unfold p6_Z
  simp only [List.forall_mem_cons]
  exact ⟨p6_S0,by simp⟩
noncomputable def p6_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p6_P : List (Nat × Nat) := [(8,10)]
noncomputable def p6_K : List CutV := p6_C.map (mkCut p6_Z)
theorem p6_W : ∀ c ∈ p6_K, CutP p6_R p6_T c := cutsGood p6_Y (by decide +kernel)
theorem p6_Q : p6_P.all (sepOK p6_T) = true := by decide +kernel
def p6_D3 : List StD := []
theorem p6_I3 : LevelN p6_R p6_T 3 p6_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p6_D4 : List StD := [
([w1,w4,w2,w0],dL 0x1,dS 0x1,dH 0x1ff01ff01ff01ff01ff6501)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p6_C4x0 : levelOK p6_T p6_K p6_P 3 (p6_D3.map Prod.fst) ((p6_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p6_I4 : LevelN p6_R p6_T 4 p6_D4 := levelStep p6_B p6_W p6_Q p6_I3 (chunks 64 p6_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p6_C4x0
  ))
theorem p6_L : LowN p6_R p6_T 5 := lowSearch p6_B p6_I4 (by decide +kernel)
def p7_T : Nat := 0xfec0fec0fec0fec0fec0fec0fec0fec0
def p7_R : List Nat := [0, 1, 2, 3]
def p7_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem p7_B : baseOK p7_T p7_R p7_E = true := by decide +kernel
theorem p7_S0 : SliceN p7_R p7_T (0x55555555555555555555555555555555,4,[1, 2, 3]) := mkSlice (w:=0) p7_B p5_B p5_L (by decide +kernel)
def p7_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1, 2, 3])]
theorem p7_Y : ∀ s ∈ p7_Z, SliceN p7_R p7_T s := by
  unfold p7_Z
  simp only [List.forall_mem_cons]
  exact ⟨p7_S0,by simp⟩
noncomputable def p7_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p7_P : List (Nat × Nat) := [(4,6),(8,9),(5,7)]
noncomputable def p7_K : List CutV := p7_C.map (mkCut p7_Z)
theorem p7_W : ∀ c ∈ p7_K, CutP p7_R p7_T c := cutsGood p7_Y (by decide +kernel)
theorem p7_Q : p7_P.all (sepOK p7_T) = true := by decide +kernel
def p7_D3 : List StD := []
theorem p7_I3 : LevelN p7_R p7_T 3 p7_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p7_D4 : List StD := [
([w1,w4,w2,w0],dL 0x1,dS 0x30201,dH 0x1ff01ff01ff01ff01ff67666501)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p7_C4x0 : levelOK p7_T p7_K p7_P 3 (p7_D3.map Prod.fst) ((p7_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p7_I4 : LevelN p7_R p7_T 4 p7_D4 := levelStep p7_B p7_W p7_Q p7_I3 (chunks 64 p7_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p7_C4x0
  ))
theorem p7_L : LowN p7_R p7_T 5 := lowSearch p7_B p7_I4 (by decide +kernel)
def p3_T : Nat := 0xfef0c000fef0c000fef0c000fef0c000
def p3_R : List Nat := [0, 1, 2, 3, 4]
def p3_E : List (Nat × Nat × Nat) := [(0,24,25),(1,12,14),(2,10,14),(3,6,14),(4,4,20)]
theorem p3_B : baseOK p3_T p3_R p3_E = true := by decide +kernel
theorem p3_S0 : SliceN p3_R p3_T (0x55555555555555555555555555555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) p3_B p4_B p4_L (by decide +kernel)
theorem p3_S1 : SliceN p3_R p3_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) p3_B p6_B p6_L (by decide +kernel)
theorem p3_S2 : SliceN p3_R p3_T (0x44444444444444444444444444444444,4,[2, 3, 4]) := mkSlice (w:=2) p3_B p5_B p5_L (by decide +kernel)
theorem p3_S3 : SliceN p3_R p3_T (0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0, 1, 2, 4]) := mkSlice (w:=8) p3_B p7_B p7_L (by decide +kernel)
def p3_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1, 2, 3, 4]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4]),(0x44444444444444444444444444444444,4,[2, 3, 4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0, 1, 2, 4])]
theorem p3_Y : ∀ s ∈ p3_Z, SliceN p3_R p3_T s := by
  unfold p3_Z
  simp only [List.forall_mem_cons]
  exact ⟨p3_S0,p3_S1,p3_S2,p3_S3,by simp⟩
noncomputable def p3_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2,dC 0x3,dC 0x4,dC 0x4020102,dC 0x4020101,dC 0x3010103,dC 0x4030104,dC 0x4020201,dC 0x4020202,dC 0x3010203,dC 0x4030204,dC 0x4020302,dC 0x4020301,dC 0x4020401,dC 0x4020402]
def p3_P : List (Nat × Nat) := [(24,26),(12,14),(17,25),(6,14),(13,14),(12,15),(24,25),(11,14),(10,14),(4,20),(4,21),(0,20),(16,20),(13,25),(9,25),(17,20)]
noncomputable def p3_K : List CutV := p3_C.map (mkCut p3_Z)
theorem p3_W : ∀ c ∈ p3_K, CutP p3_R p3_T c := cutsGood p3_Y (by decide +kernel)
theorem p3_Q : p3_P.all (sepOK p3_T) = true := by decide +kernel
def p3_D3 : List StD := []
theorem p3_I3 : LevelN p3_R p3_T 3 p3_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p3_D4 : List StD := [
([w15,w1,w2,w0,w3],dL 0x0,dS 0xc0b0a090807040302060501,dH 0x6a69ff706e6dff6a69ff6f6e6bff6a69ff6d6c6bff6865ff6a6965ff6865ff676665),
([w16,w1,w4,w2,w3],dL 0x0,dS 0xc020b0a0908070605010304,dH 0x706d6cff6f6d67ff6f6c67ff6e6d6aff6c6b6aff696867ff6665ff6665ff6665ff6665),
([w1,w17,w2,w0,w3],dL 0x0,dS 0xe020b0a03040d1007060501,dH 0x6c6bff706d6aff6c6b6aff6f6d65ff6c6bff6f65ff6e6d68ff6c6b68ff6a6968ff676665),
([w1,w4,w2,w18,w3],dL 0x0,dS 0xe020b0a03040d1007060501,dH 0x6c6bff706d6aff6c6b6aff6f6d65ff6c6bff6f65ff6e6d68ff6c6b68ff6a6968ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p3_C4x0 : levelOK p3_T p3_K p3_P 3 (p3_D3.map Prod.fst) ((p3_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p3_I4 : LevelN p3_R p3_T 4 p3_D4 := levelStep p3_B p3_W p3_Q p3_I3 (chunks 64 p3_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p3_C4x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p3_D5 : List StD := [
([w1,w4,w19,w2,w0,w3],dL 0x8007006005,dS 0x90f0e040a0d030207060501,dH 0x6d6aff706f6eff6d6a04ff6cff6a04ff6bff6965ff6a03ff696503ff6503ff0201ff0201ff0201ff680201ff676665),
([w1,w4,w2,w0,w3,w20],dL 0xc00b00a009,dS 0xf090e020b0a03040d1007060501,dH 0x72ff6b04ff6c6bff71ff706d6aff6c6b6aff6503ff6f6d65ff6c6bff6f65ff680201ff6e6d68ff6c6b68ff6a6968ff676665),
([w21,w1,w4,w2,w0,w3],dL 0xe00d,dS 0xc0d0f0a040309020107,dH 0x6a69ff6e6d6cff6a69ff6766ff6a69ff6766ff0201ff0201ff0201ff0201ff6bff6a69ff68ff6766ff650201),
([w22,w1,w4,w2,w0,w3],dL 0x1000f,dS 0xc0a090f03040d010207,dH 0x6a69ff6e6d6cff6a69ff6766ff6a69ff6766ff0201ff0201ff0201ff0201ff6bff6a69ff68ff6766ff650201)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p3_C5x0 : levelOK p3_T p3_K p3_P 4 (p3_D4.map Prod.fst) ((p3_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p3_I5 : LevelN p3_R p3_T 5 p3_D5 := levelStep p3_B p3_W p3_Q p3_I4 (chunks 64 p3_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p3_C5x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p3_D6 : List StD := [
([w1,w4,w2,w0,w3],dL 0x4003002001,dS 0xd0a090f04030201,dH 0x686704ff6c6b6a69ff686704ff666503ff670403ff666503ff0201ff0201ff0201ff0201)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p3_C6x0 : levelOK p3_T p3_K p3_P 5 (p3_D5.map Prod.fst) ((p3_D6.drop (0*64)).take 64) = true := by decide +kernel
theorem p3_I6 : LevelN p3_R p3_T 6 p3_D6 := levelStep p3_B p3_W p3_Q p3_I5 (chunks 64 p3_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p3_C6x0
  ))
theorem p3_L : LowN p3_R p3_T 7 := lowSearch p3_B p3_I6 (by decide +kernel)
def p2_T : Nat := 0xfffcff00f8a80000fffcff00f8a80000
def p2_R : List Nat := [0, 1, 2, 3, 4, 5]
def p2_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,17,21),(3,20,28),(4,3,19),(5,8,40)]
theorem p2_B : baseOK p2_T p2_R p2_E = true := by decide +kernel
theorem p2_S0 : SliceN p2_R p2_T (0x55555555555555555555555555555555,7,[1, 2, 3, 4, 5]) := mkSlice (w:=0) p2_B p3_B p3_L (by decide +kernel)
def p2_Z : List SliceD := [(0x55555555555555555555555555555555,7,[1, 2, 3, 4, 5])]
theorem p2_Y : ∀ s ∈ p2_Z, SliceN p2_R p2_T s := by
  unfold p2_Z
  simp only [List.forall_mem_cons]
  exact ⟨p2_S0,by simp⟩
noncomputable def p2_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p2_P : List (Nat × Nat) := []
noncomputable def p2_K : List CutV := p2_C.map (mkCut p2_Z)
theorem p2_W : ∀ c ∈ p2_K, CutP p2_R p2_T c := cutsGood p2_Y (by decide +kernel)
theorem p2_Q : p2_P.all (sepOK p2_T) = true := by decide +kernel
def p2_D6 : List StD := []
theorem p2_I6 : LevelN p2_R p2_T 6 p2_D6 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p2_D7 : List StD := [
([w1,w4,w2,w0,w3,w5],dL 0x1,dS 0x0,dH 0x1ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p2_C7x0 : levelOK p2_T p2_K p2_P 6 (p2_D6.map Prod.fst) ((p2_D7.drop (0*64)).take 64) = true := by decide +kernel
theorem p2_I7 : LevelN p2_R p2_T 7 p2_D7 := levelStep p2_B p2_W p2_Q p2_I6 (chunks 64 p2_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p2_C7x0
  ))
theorem p2_L : LowN p2_R p2_T 8 := lowSearch p2_B p2_I7 (by decide +kernel)
def p10_T : Nat := 0xfa80fa80fa80fa80fa80fa80fa80fa80
def p10_R : List Nat := [0, 1, 2, 3]
def p10_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
theorem p10_B : baseOK p10_T p10_R p10_E = true := by decide +kernel
theorem p10_S0 : SliceN p10_R p10_T (0xcccccccccccccccccccccccccccccccc,4,[0, 2, 3]) := mkSlice (w:=2) p10_B p5_B p5_L (by decide +kernel)
def p10_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0, 2, 3])]
theorem p10_Y : ∀ s ∈ p10_Z, SliceN p10_R p10_T s := by
  unfold p10_Z
  simp only [List.forall_mem_cons]
  exact ⟨p10_S0,by simp⟩
noncomputable def p10_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p10_P : List (Nat × Nat) := []
noncomputable def p10_K : List CutV := p10_C.map (mkCut p10_Z)
theorem p10_W : ∀ c ∈ p10_K, CutP p10_R p10_T c := cutsGood p10_Y (by decide +kernel)
theorem p10_Q : p10_P.all (sepOK p10_T) = true := by decide +kernel
def p10_D3 : List StD := []
theorem p10_I3 : LevelN p10_R p10_T 3 p10_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p10_D4 : List StD := [
([w1,w4,w2,w0],dL 0x1,dS 0x0,dH 0x1ff01ff01ff01ff01ff01)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p10_C4x0 : levelOK p10_T p10_K p10_P 3 (p10_D3.map Prod.fst) ((p10_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p10_I4 : LevelN p10_R p10_T 4 p10_D4 := levelStep p10_B p10_W p10_Q p10_I3 (chunks 64 p10_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p10_C4x0
  ))
theorem p10_L : LowN p10_R p10_T 5 := lowSearch p10_B p10_I4 (by decide +kernel)
def p9_T : Nat := 0xfc88a000fc88a000fc88a000fc88a000
def p9_R : List Nat := [0, 1, 2, 3, 4]
def p9_E : List (Nat × Nat × Nat) := [(0,12,13),(1,17,19),(2,9,13),(3,5,13),(4,3,19)]
theorem p9_B : baseOK p9_T p9_R p9_E = true := by decide +kernel
theorem p9_S0 : SliceN p9_R p9_T (0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4]) := mkSlice (w:=2) p9_B p10_B p10_L (by decide +kernel)
def p9_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4])]
theorem p9_Y : ∀ s ∈ p9_Z, SliceN p9_R p9_T s := by
  unfold p9_Z
  simp only [List.forall_mem_cons]
  exact ⟨p9_S0,by simp⟩
noncomputable def p9_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p9_P : List (Nat × Nat) := [(24,26),(12,13),(17,19),(14,15),(24,28),(18,19),(9,13),(18,26),(5,13),(10,26),(3,19),(11,15),(21,23),(12,28)]
noncomputable def p9_K : List CutV := p9_C.map (mkCut p9_Z)
theorem p9_W : ∀ c ∈ p9_K, CutP p9_R p9_T c := cutsGood p9_Y (by decide +kernel)
theorem p9_Q : p9_P.all (sepOK p9_T) = true := by decide +kernel
def p9_D4 : List StD := []
theorem p9_I4 : LevelN p9_R p9_T 4 p9_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p9_D5 : List StD := [
([w1,w4,w2,w0,w3],dL 0x1,dS 0xe0d0c0b0a090807060504030201,dH 0x1ff01ff01ff7201ff6d6c6765ff71706965ff6f6e6a66ff6d6c6a66ff6b6a6966ff68676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p9_C5x0 : levelOK p9_T p9_K p9_P 4 (p9_D4.map Prod.fst) ((p9_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p9_I5 : LevelN p9_R p9_T 5 p9_D5 := levelStep p9_B p9_W p9_Q p9_I4 (chunks 64 p9_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p9_C5x0
  ))
theorem p9_L : LowN p9_R p9_T 6 := lowSearch p9_B p9_I5 (by decide +kernel)
def p11_T : Nat := 0xffaaec00ffaaec00ffaaec00ffaaec00
def p11_R : List Nat := [0, 1, 2, 3, 4]
def p11_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,9,13),(3,2,10),(4,1,17)]
theorem p11_B : baseOK p11_T p11_R p11_E = true := by decide +kernel
theorem p11_S0 : SliceN p11_R p11_T (0x33333333333333333333333333333333,5,[0, 2, 3, 4]) := mkSlice (w:=0) p11_B p10_B p10_L (by decide +kernel)
def p11_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0, 2, 3, 4])]
theorem p11_Y : ∀ s ∈ p11_Z, SliceN p11_R p11_T s := by
  unfold p11_Z
  simp only [List.forall_mem_cons]
  exact ⟨p11_S0,by simp⟩
noncomputable def p11_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p11_P : List (Nat × Nat) := [(8,10),(12,13),(9,11),(18,19)]
noncomputable def p11_K : List CutV := p11_C.map (mkCut p11_Z)
theorem p11_W : ∀ c ∈ p11_K, CutP p11_R p11_T c := cutsGood p11_Y (by decide +kernel)
theorem p11_Q : p11_P.all (sepOK p11_T) = true := by decide +kernel
def p11_D4 : List StD := []
theorem p11_I4 : LevelN p11_R p11_T 4 p11_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p11_D5 : List StD := [
([w1,w4,w2,w0,w3],dL 0x1,dS 0x4030201,dH 0x1ff01ff01ff01ff01ff01ff01ff01ff01ff68676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p11_C5x0 : levelOK p11_T p11_K p11_P 4 (p11_D4.map Prod.fst) ((p11_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p11_I5 : LevelN p11_R p11_T 5 p11_D5 := levelStep p11_B p11_W p11_Q p11_I4 (chunks 64 p11_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p11_C5x0
  ))
theorem p11_L : LowN p11_R p11_T 6 := lowSearch p11_B p11_I5 (by decide +kernel)
def p12_T : Nat := 0xf0a0c000f0a0c000f0a0c000f0a0c000
def p12_R : List Nat := [0, 1, 2, 3, 4]
def p12_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21)]
theorem p12_B : baseOK p12_T p12_R p12_E = true := by decide +kernel
def p12_Z : List SliceD := []
theorem p12_Y : ∀ s ∈ p12_Z, SliceN p12_R p12_T s := by intro s h; cases h
noncomputable def p12_C : List (Nat × List (Nat × Nat × Nat)) := []
def p12_P : List (Nat × Nat) := [(12,14),(13,14),(12,15),(10,14),(11,14),(10,15),(6,14),(7,14),(6,15),(12,28),(5,21),(17,21),(20,28),(7,21)]
noncomputable def p12_K : List CutV := p12_C.map (mkCut p12_Z)
theorem p12_W : ∀ c ∈ p12_K, CutP p12_R p12_T c := cutsGood p12_Y (by decide +kernel)
theorem p12_Q : p12_P.all (sepOK p12_T) = true := by decide +kernel
def p12_D3 : List StD := []
theorem p12_I3 : LevelN p12_R p12_T 3 p12_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p12_D4 : List StD := [
([w1,w4,w2,w0,w3],dL 0x0,dS 0xe0d0c0b0a090807060504030201,dH 0x716bff7068ff7068ff726e65ff716bff7068ff6f6eff6d6c6bff6a6968ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p12_C4x0 : levelOK p12_T p12_K p12_P 3 (p12_D3.map Prod.fst) ((p12_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p12_I4 : LevelN p12_R p12_T 4 p12_D4 := levelStep p12_B p12_W p12_Q p12_I3 (chunks 64 p12_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p12_C4x0
  ))
theorem p12_L : LowN p12_R p12_T 5 := lowSearch p12_B p12_I4 (by decide +kernel)
def p13_T : Nat := 0xfcccf800fcccf800fcccf800fcccf800
def p13_R : List Nat := [0, 1, 2, 3, 4]
def p13_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,2,18)]
theorem p13_B : baseOK p13_T p13_R p13_E = true := by decide +kernel
def p13_Z : List SliceD := []
theorem p13_Y : ∀ s ∈ p13_Z, SliceN p13_R p13_T s := by intro s h; cases h
noncomputable def p13_C : List (Nat × List (Nat × Nat × Nat)) := []
def p13_P : List (Nat × Nat) := [(16,18),(9,11),(10,11),(9,12),(8,12),(4,12),(2,11),(3,18),(2,18),(10,12),(3,11),(6,18),(10,18)]
noncomputable def p13_K : List CutV := p13_C.map (mkCut p13_Z)
theorem p13_W : ∀ c ∈ p13_K, CutP p13_R p13_T c := cutsGood p13_Y (by decide +kernel)
theorem p13_Q : p13_P.all (sepOK p13_T) = true := by decide +kernel
def p13_D3 : List StD := []
theorem p13_I3 : LevelN p13_R p13_T 3 p13_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p13_D4 : List StD := [
([w1,w4,w2,w0,w3],dL 0x0,dS 0xd0c0b0a090807060504030201,dH 0x716d6aff706d69ff6f6aff6665ff6665ff6e6965ff6d6c67ff6b6a67ff696867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p13_C4x0 : levelOK p13_T p13_K p13_P 3 (p13_D3.map Prod.fst) ((p13_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p13_I4 : LevelN p13_R p13_T 4 p13_D4 := levelStep p13_B p13_W p13_Q p13_I3 (chunks 64 p13_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p13_C4x0
  ))
theorem p13_L : LowN p13_R p13_T 5 := lowSearch p13_B p13_I4 (by decide +kernel)
def p15_T : Nat := 0xf8a0f8a0f8a0f8a0f8a0f8a0f8a0f8a0
def p15_R : List Nat := [0, 1, 2, 3]
def p15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
theorem p15_B : baseOK p15_T p15_R p15_E = true := by decide +kernel
theorem p15_S0 : SliceN p15_R p15_T (0xcccccccccccccccccccccccccccccccc,4,[0, 2, 3]) := mkSlice (w:=2) p15_B p5_B p5_L (by decide +kernel)
def p15_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0, 2, 3])]
theorem p15_Y : ∀ s ∈ p15_Z, SliceN p15_R p15_T s := by
  unfold p15_Z
  simp only [List.forall_mem_cons]
  exact ⟨p15_S0,by simp⟩
noncomputable def p15_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p15_P : List (Nat × Nat) := []
noncomputable def p15_K : List CutV := p15_C.map (mkCut p15_Z)
theorem p15_W : ∀ c ∈ p15_K, CutP p15_R p15_T c := cutsGood p15_Y (by decide +kernel)
theorem p15_Q : p15_P.all (sepOK p15_T) = true := by decide +kernel
def p15_D3 : List StD := []
theorem p15_I3 : LevelN p15_R p15_T 3 p15_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p15_D4 : List StD := [
([w1,w4,w2,w0],dL 0x1,dS 0x0,dH 0x1ff01ff01ff01ff01ff01)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p15_C4x0 : levelOK p15_T p15_K p15_P 3 (p15_D3.map Prod.fst) ((p15_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p15_I4 : LevelN p15_R p15_T 4 p15_D4 := levelStep p15_B p15_W p15_Q p15_I3 (chunks 64 p15_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p15_C4x0
  ))
theorem p15_L : LowN p15_R p15_T 5 := lowSearch p15_B p15_I4 (by decide +kernel)
def p14_T : Nat := 0xffa0ee00ffa0ee00ffa0ee00ffa0ee00
def p14_R : List Nat := [0, 1, 2, 3, 4]
def p14_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,17,21),(3,1,9),(4,5,21)]
theorem p14_B : baseOK p14_T p14_R p14_E = true := by decide +kernel
theorem p14_S0 : SliceN p14_R p14_T (0x33333333333333333333333333333333,5,[0, 2, 3, 4]) := mkSlice (w:=0) p14_B p15_B p15_L (by decide +kernel)
def p14_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0, 2, 3, 4])]
theorem p14_Y : ∀ s ∈ p14_Z, SliceN p14_R p14_T s := by
  unfold p14_Z
  simp only [List.forall_mem_cons]
  exact ⟨p14_S0,by simp⟩
noncomputable def p14_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p14_P : List (Nat × Nat) := [(8,10),(8,9)]
noncomputable def p14_K : List CutV := p14_C.map (mkCut p14_Z)
theorem p14_W : ∀ c ∈ p14_K, CutP p14_R p14_T c := cutsGood p14_Y (by decide +kernel)
theorem p14_Q : p14_P.all (sepOK p14_T) = true := by decide +kernel
def p14_D4 : List StD := []
theorem p14_I4 : LevelN p14_R p14_T 4 p14_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p14_D5 : List StD := [
([w1,w4,w2,w0,w3],dL 0x1,dS 0x201,dH 0x1ff01ff01ff01ff01ff01ff01ff01ff01ff666501)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p14_C5x0 : levelOK p14_T p14_K p14_P 4 (p14_D4.map Prod.fst) ((p14_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p14_I5 : LevelN p14_R p14_T 5 p14_D5 := levelStep p14_B p14_W p14_Q p14_I4 (chunks 64 p14_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p14_C5x0
  ))
theorem p14_L : LowN p14_R p14_T 6 := lowSearch p14_B p14_I5 (by decide +kernel)
def p17_T : Nat := 0xfca0fca0fca0fca0fca0fca0fca0fca0
def p17_R : List Nat := [0, 1, 2, 3]
def p17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10)]
theorem p17_B : baseOK p17_T p17_R p17_E = true := by decide +kernel
def p17_Z : List SliceD := []
theorem p17_Y : ∀ s ∈ p17_Z, SliceN p17_R p17_T s := by intro s h; cases h
noncomputable def p17_C : List (Nat × List (Nat × Nat × Nat)) := []
def p17_P : List (Nat × Nat) := [(4,5),(5,6),(4,7),(8,12),(0,5),(3,10),(2,10),(3,5),(1,7),(4,12)]
noncomputable def p17_K : List CutV := p17_C.map (mkCut p17_Z)
theorem p17_W : ∀ c ∈ p17_K, CutP p17_R p17_T c := cutsGood p17_Y (by decide +kernel)
theorem p17_Q : p17_P.all (sepOK p17_T) = true := by decide +kernel
def p17_D2 : List StD := []
theorem p17_I2 : LevelN p17_R p17_T 2 p17_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p17_D3 : List StD := [
([w1,w4,w2,w0],dL 0x0,dS 0xa090807060504030201,dH 0x6e6bff6e6bff6d6c68ff6b6a65ff696865ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p17_C3x0 : levelOK p17_T p17_K p17_P 2 (p17_D2.map Prod.fst) ((p17_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p17_I3 : LevelN p17_R p17_T 3 p17_D3 := levelStep p17_B p17_W p17_Q p17_I2 (chunks 64 p17_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p17_C3x0
  ))
theorem p17_L : LowN p17_R p17_T 4 := lowSearch p17_B p17_I3 (by decide +kernel)
def p16_T : Nat := 0xfff0eec0fff0eec0fff0eec0fff0eec0
def p16_R : List Nat := [0, 1, 2, 3, 4]
def p16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,4,20)]
theorem p16_B : baseOK p16_T p16_R p16_E = true := by decide +kernel
theorem p16_S0 : SliceN p16_R p16_T (0x33333333333333333333333333333333,4,[0, 2, 3, 4]) := mkSlice (w:=0) p16_B p17_B p17_L (by decide +kernel)
def p16_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0, 2, 3, 4])]
theorem p16_Y : ∀ s ∈ p16_Z, SliceN p16_R p16_T s := by
  unfold p16_Z
  simp only [List.forall_mem_cons]
  exact ⟨p16_S0,by simp⟩
noncomputable def p16_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p16_P : List (Nat × Nat) := [(4,6),(5,6),(4,7),(2,6),(3,6),(2,7),(2,10),(1,9),(8,9),(5,20),(4,20),(8,10)]
noncomputable def p16_K : List CutV := p16_C.map (mkCut p16_Z)
theorem p16_W : ∀ c ∈ p16_K, CutP p16_R p16_T c := cutsGood p16_Y (by decide +kernel)
theorem p16_Q : p16_P.all (sepOK p16_T) = true := by decide +kernel
def p16_D3 : List StD := []
theorem p16_I3 : LevelN p16_R p16_T 3 p16_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p16_D4 : List StD := [
([w1,w4,w2,w0,w3],dL 0x1,dS 0xc0b0a090807060504030201,dH 0x1ff01ff01ff6501ff7065ff7065ff6f6e6dff6c6bff6a6968ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p16_C4x0 : levelOK p16_T p16_K p16_P 3 (p16_D3.map Prod.fst) ((p16_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p16_I4 : LevelN p16_R p16_T 4 p16_D4 := levelStep p16_B p16_W p16_Q p16_I3 (chunks 64 p16_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p16_C4x0
  ))
theorem p16_L : LowN p16_R p16_T 5 := lowSearch p16_B p16_I4 (by decide +kernel)
def p18_T : Nat := 0xeec00000eec00000eec00000eec00000
def p18_R : List Nat := [0, 1, 2, 3, 4]
def p18_E : List (Nat × Nat × Nat) := [(0,24,25),(1,20,22),(2,18,22),(3,17,25),(4,6,22)]
theorem p18_B : baseOK p18_T p18_R p18_E = true := by decide +kernel
def p18_Z : List SliceD := []
theorem p18_Y : ∀ s ∈ p18_Z, SliceN p18_R p18_T s := by intro s h; cases h
noncomputable def p18_C : List (Nat × List (Nat × Nat × Nat)) := []
def p18_P : List (Nat × Nat) := [(20,22),(21,22),(20,23),(18,22),(19,22),(18,23),(18,26),(17,25),(6,22),(7,22),(6,23),(24,26),(9,25),(21,25)]
noncomputable def p18_K : List CutV := p18_C.map (mkCut p18_Z)
theorem p18_W : ∀ c ∈ p18_K, CutP p18_R p18_T c := cutsGood p18_Y (by decide +kernel)
theorem p18_Q : p18_P.all (sepOK p18_T) = true := by decide +kernel
def p18_D3 : List StD := []
theorem p18_I3 : LevelN p18_R p18_T 3 p18_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p18_D4 : List StD := [
([w1,w4,w2,w0,w3],dL 0x0,dS 0xe0d0c0b0a090807060504030201,dH 0x716dff716dff726b68ff716dff7065ff7065ff6f6e6dff6c6bff6a6968ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p18_C4x0 : levelOK p18_T p18_K p18_P 3 (p18_D3.map Prod.fst) ((p18_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p18_I4 : LevelN p18_R p18_T 4 p18_D4 := levelStep p18_B p18_W p18_Q p18_I3 (chunks 64 p18_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p18_C4x0
  ))
theorem p18_L : LowN p18_R p18_T 5 := lowSearch p18_B p18_I4 (by decide +kernel)
def p19_T : Nat := 0xfc88fc88fc88fc88fc88fc88fc88fc88
def p19_R : List Nat := [0, 1, 2, 3]
def p19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,2,10)]
theorem p19_B : baseOK p19_T p19_R p19_E = true := by decide +kernel
def p19_Z : List SliceD := []
theorem p19_Y : ∀ s ∈ p19_Z, SliceN p19_R p19_T s := by intro s h; cases h
noncomputable def p19_C : List (Nat × List (Nat × Nat × Nat)) := []
def p19_P : List (Nat × Nat) := [(8,10),(1,3),(2,3),(3,6),(2,7),(5,12),(2,10),(3,5),(1,7),(6,10),(0,12)]
noncomputable def p19_K : List CutV := p19_C.map (mkCut p19_Z)
theorem p19_W : ∀ c ∈ p19_K, CutP p19_R p19_T c := cutsGood p19_Y (by decide +kernel)
theorem p19_Q : p19_P.all (sepOK p19_T) = true := by decide +kernel
def p19_D2 : List StD := []
theorem p19_I2 : LevelN p19_R p19_T 2 p19_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p19_D3 : List StD := [
([w1,w4,w2,w0],dL 0x0,dS 0xb0a090807060504030201,dH 0x6f6e6bff6665ff6d6c65ff6b6a67ff696867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p19_C3x0 : levelOK p19_T p19_K p19_P 2 (p19_D2.map Prod.fst) ((p19_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p19_I3 : LevelN p19_R p19_T 3 p19_D3 := levelStep p19_B p19_W p19_Q p19_I2 (chunks 64 p19_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p19_C3x0
  ))
theorem p19_L : LowN p19_R p19_T 4 := lowSearch p19_B p19_I3 (by decide +kernel)
def p21_T : Nat := 0xeae0eae0eae0eae0eae0eae0eae0eae0
def p21_R : List Nat := [0, 1, 2, 3]
def p21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem p21_B : baseOK p21_T p21_R p21_E = true := by decide +kernel
def p21_Z : List SliceD := []
theorem p21_Y : ∀ s ∈ p21_Z, SliceN p21_R p21_T s := by intro s h; cases h
noncomputable def p21_C : List (Nat × List (Nat × Nat × Nat)) := []
def p21_P : List (Nat × Nat) := [(4,5),(9,10),(4,6),(2,6),(0,5),(1,9),(0,9),(1,5),(3,9),(6,10)]
noncomputable def p21_K : List CutV := p21_C.map (mkCut p21_Z)
theorem p21_W : ∀ c ∈ p21_K, CutP p21_R p21_T c := cutsGood p21_Y (by decide +kernel)
theorem p21_Q : p21_P.all (sepOK p21_T) = true := by decide +kernel
def p21_D2 : List StD := []
theorem p21_I2 : LevelN p21_R p21_T 2 p21_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p21_D3 : List StD := [
([w1,w4,w2,w0],dL 0x0,dS 0xa090807060504030201,dH 0x6e6a68ff6d6a67ff6c68ff6b6a65ff696865ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p21_C3x0 : levelOK p21_T p21_K p21_P 2 (p21_D2.map Prod.fst) ((p21_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p21_I3 : LevelN p21_R p21_T 3 p21_D3 := levelStep p21_B p21_W p21_Q p21_I2 (chunks 64 p21_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p21_C3x0
  ))
theorem p21_L : LowN p21_R p21_T 4 := lowSearch p21_B p21_I3 (by decide +kernel)
def p20_T : Nat := 0xfc88fc00fc88fc00fc88fc00fc88fc00
def p20_R : List Nat := [0, 1, 2, 3, 4]
def p20_E : List (Nat × Nat × Nat) := [(0,18,19),(1,8,10),(2,8,12),(3,2,10),(4,3,19)]
theorem p20_B : baseOK p20_T p20_R p20_E = true := by decide +kernel
theorem p20_S0 : SliceN p20_R p20_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1, 2, 3, 4]) := mkSlice (w:=1) p20_B p21_B p21_L (by decide +kernel)
def p20_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1, 2, 3, 4])]
theorem p20_Y : ∀ s ∈ p20_Z, SliceN p20_R p20_T s := by
  unfold p20_Z
  simp only [List.forall_mem_cons]
  exact ⟨p20_S0,by simp⟩
noncomputable def p20_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p20_P : List (Nat × Nat) := [(8,10),(9,10),(8,11),(8,12),(9,12),(8,13),(2,10),(3,10),(2,11)]
noncomputable def p20_K : List CutV := p20_C.map (mkCut p20_Z)
theorem p20_W : ∀ c ∈ p20_K, CutP p20_R p20_T c := cutsGood p20_Y (by decide +kernel)
theorem p20_Q : p20_P.all (sepOK p20_T) = true := by decide +kernel
def p20_D3 : List StD := []
theorem p20_I3 : LevelN p20_R p20_T 3 p20_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p20_D4 : List StD := [
([w1,w4,w2,w0,w3],dL 0x1,dS 0x90807060504030201,dH 0x1ff01ff01ff01ff01ff01ff01ff6d6c6bff6a6968ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p20_C4x0 : levelOK p20_T p20_K p20_P 3 (p20_D3.map Prod.fst) ((p20_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p20_I4 : LevelN p20_R p20_T 4 p20_D4 := levelStep p20_B p20_W p20_Q p20_I3 (chunks 64 p20_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p20_C4x0
  ))
theorem p20_L : LowN p20_R p20_T 5 := lowSearch p20_B p20_I4 (by decide +kernel)
def p22_T : Nat := 0xeec0eec0eec0eec0eec0eec0eec0eec0
def p22_R : List Nat := [0, 1, 2, 3]
def p22_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem p22_B : baseOK p22_T p22_R p22_E = true := by decide +kernel
def p22_Z : List SliceD := []
theorem p22_Y : ∀ s ∈ p22_Z, SliceN p22_R p22_T s := by intro s h; cases h
noncomputable def p22_C : List (Nat × List (Nat × Nat × Nat)) := []
def p22_P : List (Nat × Nat) := [(4,6),(5,6),(4,7),(2,6),(3,6),(2,7),(2,10),(1,9),(8,10),(5,9)]
noncomputable def p22_K : List CutV := p22_C.map (mkCut p22_Z)
theorem p22_W : ∀ c ∈ p22_K, CutP p22_R p22_T c := cutsGood p22_Y (by decide +kernel)
theorem p22_Q : p22_P.all (sepOK p22_T) = true := by decide +kernel
def p22_D2 : List StD := []
theorem p22_I2 : LevelN p22_R p22_T 2 p22_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p22_D3 : List StD := [
([w1,w4,w2,w0],dL 0x0,dS 0xa090807060504030201,dH 0x6e6b68ff6d65ff6d65ff6c6bff6a6968ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p22_C3x0 : levelOK p22_T p22_K p22_P 2 (p22_D2.map Prod.fst) ((p22_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p22_I3 : LevelN p22_R p22_T 3 p22_D3 := levelStep p22_B p22_W p22_Q p22_I2 (chunks 64 p22_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p22_C3x0
  ))
theorem p22_L : LowN p22_R p22_T 4 := lowSearch p22_B p22_I3 (by decide +kernel)
def p8_T : Nat := 0xfff0a0a0eec00000fff0a0a0eec00000
def p8_R : List Nat := [0, 1, 2, 3, 4, 5]
def p8_E : List (Nat × Nat × Nat) := [(0,24,25),(1,20,22),(2,18,22),(3,17,25),(4,6,22),(5,5,37)]
theorem p8_B : baseOK p8_T p8_R p8_E = true := by decide +kernel
theorem p8_S0 : SliceN p8_R p8_T (0x33333333333333333333333333333333,6,[0, 2, 3, 4, 5]) := mkSlice (w:=0) p8_B p9_B p9_L (by decide +kernel)
theorem p8_S1 : SliceN p8_R p8_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6,[0, 1, 3, 4, 5]) := mkSlice (w:=4) p8_B p11_B p11_L (by decide +kernel)
theorem p8_S2 : SliceN p8_R p8_T (0xff00ff00ff00ff00ff00ff00ff00ff,5,[0, 1, 2, 4, 5]) := mkSlice (w:=0) p8_B p12_B p12_L (by decide +kernel)
theorem p8_S3 : SliceN p8_R p8_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4, 5]) := mkSlice (w:=1) p8_B p13_B p13_L (by decide +kernel)
theorem p8_S4 : SliceN p8_R p8_T (0xff00ff00ff00ff00ff00ff00ff00ff00,6,[0, 1, 2, 4, 5]) := mkSlice (w:=8) p8_B p14_B p14_L (by decide +kernel)
theorem p8_S5 : SliceN p8_R p8_T (0xffff0000ffff0000ffff0000ffff0000,5,[0, 1, 2, 3, 5]) := mkSlice (w:=16) p8_B p16_B p16_L (by decide +kernel)
theorem p8_S6 : SliceN p8_R p8_T (0xffffffff00000000ffffffff,5,[0, 1, 2, 3, 4]) := mkSlice (w:=0) p8_B p18_B p18_L (by decide +kernel)
theorem p8_S7 : SliceN p8_R p8_T (0x33333333000000003333333300000000,4,[0, 2, 3, 4]) := mkSlice (w:=32) p8_B p19_B p19_L (by decide +kernel)
theorem p8_S8 : SliceN p8_R p8_T (0x33330000333300003333000033330000,4,[0, 2, 3, 5]) := mkSlice (w:=16) p8_B p17_B p17_L (by decide +kernel)
theorem p8_S9 : SliceN p8_R p8_T (0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4, 5]) := mkSlice (w:=2) p8_B p20_B p20_L (by decide +kernel)
theorem p8_S10 : SliceN p8_R p8_T (0x88888888888888888888888888888888,4,[2, 3, 4, 5]) := mkSlice (w:=3) p8_B p21_B p21_L (by decide +kernel)
theorem p8_S11 : SliceN p8_R p8_T (0xffff000000000000ffff0000,4,[0, 1, 2, 3]) := mkSlice (w:=16) p8_B p22_B p22_L (by decide +kernel)
def p8_Z : List SliceD := [(0x33333333333333333333333333333333,6,[0, 2, 3, 4, 5]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6,[0, 1, 3, 4, 5]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0, 1, 2, 4, 5]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4, 5]),(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[0, 1, 2, 4, 5]),(0xffff0000ffff0000ffff0000ffff0000,5,[0, 1, 2, 3, 5]),(0xffffffff00000000ffffffff,5,[0, 1, 2, 3, 4]),(0x33333333000000003333333300000000,4,[0, 2, 3, 4]),(0x33330000333300003333000033330000,4,[0, 2, 3, 5]),(0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4, 5]),(0x88888888888888888888888888888888,4,[2, 3, 4, 5]),(0xffff000000000000ffff0000,4,[0, 1, 2, 3])]
theorem p8_Y : ∀ s ∈ p8_Z, SliceN p8_R p8_T s := by
  unfold p8_Z
  simp only [List.forall_mem_cons]
  exact ⟨p8_S0,p8_S1,p8_S2,p8_S3,p8_S4,p8_S5,p8_S6,p8_S7,p8_S8,p8_S9,p8_S10,p8_S11,by simp⟩
noncomputable def p8_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2,dC 0x3,dC 0x4,dC 0x5,dC 0x6,dC 0x7,dC 0x8,dC 0x9,dC 0xa,dC 0xb,dC 0x5020202,dC 0xc,dC 0x4030101,dC 0x4030102]
def p8_P : List (Nat × Nat) := [(21,23),(20,22),(18,22),(19,23),(18,26),(24,25),(16,25),(17,25),(7,23),(5,37),(21,53),(7,22),(6,22),(36,37),(20,52),(24,26),(36,52),(7,37),(21,25),(10,26),(1,37),(13,37),(48,52),(21,29),(41,45),(24,56),(48,56),(36,54),(15,45),(9,25),(38,39)]
noncomputable def p8_K : List CutV := p8_C.map (mkCut p8_Z)
theorem p8_W : ∀ c ∈ p8_K, CutP p8_R p8_T c := cutsGood p8_Y (by decide +kernel)
theorem p8_Q : p8_P.all (sepOK p8_T) = true := by decide +kernel
def p8_D5 : List StD := []
theorem p8_I5 : LevelN p8_R p8_T 5 p8_D5 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p8_D6 : List StD := [
([w23,w1,w4,w2,w0,w3,w5],dL 0x0,dS 0x161514131211100f0e0d0c0b0a0908050403010206,dH 0x6e6dff796d6aff7770ff786d68ff7770ff766a68ff756d66ff7470ff7366ff7366ff726dff71706fff6b6aff6968ff6766ff6e6dff6cff6b6aff6968ff6766ff65),
([w24,w1,w2,w0,w3,w5],dL 0xa009001,dS 0x1c1b1a1419180f090d040b0a08051710030106020e,dH 0x797102ff78776e6cff767102ff776e6b69ff767102ff75746c69ff736e6765ff727102ff6d6c6765ff70696765ff6f6e660302ff01ff6d6c6a66ff6b6a6966ff68676665),
([w1,w2,w0,w3,w5,w6],dL 0xd00c00b007,dS 0xa1e11011d1014191812090d08050e040603,dH 0x760201ff750402ff740401ff737102ff726d01ff706b04ff710302ff6f6d0301ff706f6b65ff6f6e6965ff686602ff6d680201ff6c6b6866ff6a696866ff68676665),
([w1,w4,w2,w11,w3,w5],dL 0x300f00d00600e,dS 0x1a141918121110170a0f090d080504031f010602,dH 0x700302ff780503ff770502ff710403ff760402ff756b690504ff740301ff736d650201ff726c6b65ff72716965ff706f6866ff6e6d6866ff6c6b6866ff6a696866ff68676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p8_C6x0 : levelOK p8_T p8_K p8_P 5 (p8_D5.map Prod.fst) ((p8_D6.drop (0*64)).take 64) = true := by decide +kernel
theorem p8_I6 : LevelN p8_R p8_T 6 p8_D6 := levelStep p8_B p8_W p8_Q p8_I5 (chunks 64 p8_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p8_C6x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p8_D7 : List StD := [
([w1,w4,w2,w0,w3,w5],dL 0x8007006005004003002001,dS 0xa19120f0e0d07060504030201,dH 0x716e0807ff6e690805ff6c0605ff706702ff706702ff670502ff6f6501ff6c6501ff650501ff670201ff6e6d6a080704ff6d6c6a0604ff6b6a69050403ff686702ff666501)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p8_C7x0 : levelOK p8_T p8_K p8_P 6 (p8_D6.map Prod.fst) ((p8_D7.drop (0*64)).take 64) = true := by decide +kernel
theorem p8_I7 : LevelN p8_R p8_T 7 p8_D7 := levelStep p8_B p8_W p8_Q p8_I6 (chunks 64 p8_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p8_C7x0
  ))
theorem p8_L : LowN p8_R p8_T 8 := lowSearch p8_B p8_I7 (by decide +kernel)
def p23_T : Nat := 0xfffcff88f0a00000fffcff88f0a00000
def p23_R : List Nat := [0, 1, 2, 3, 4, 5]
def p23_E : List (Nat × Nat × Nat) := [(0,20,21),(1,33,35),(2,17,21),(3,20,28),(4,5,21),(5,3,35)]
theorem p23_B : baseOK p23_T p23_R p23_E = true := by decide +kernel
theorem p23_S0 : SliceN p23_R p23_T (0x55555555555555555555555555555555,7,[1, 2, 3, 4, 5]) := mkSlice (w:=0) p23_B p3_B p3_L (by decide +kernel)
def p23_Z : List SliceD := [(0x55555555555555555555555555555555,7,[1, 2, 3, 4, 5])]
theorem p23_Y : ∀ s ∈ p23_Z, SliceN p23_R p23_T s := by
  unfold p23_Z
  simp only [List.forall_mem_cons]
  exact ⟨p23_S0,by simp⟩
noncomputable def p23_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p23_P : List (Nat × Nat) := []
noncomputable def p23_K : List CutV := p23_C.map (mkCut p23_Z)
theorem p23_W : ∀ c ∈ p23_K, CutP p23_R p23_T c := cutsGood p23_Y (by decide +kernel)
theorem p23_Q : p23_P.all (sepOK p23_T) = true := by decide +kernel
def p23_D6 : List StD := []
theorem p23_I6 : LevelN p23_R p23_T 6 p23_D6 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p23_D7 : List StD := [
([w1,w4,w2,w0,w3,w5],dL 0x1,dS 0x0,dH 0x1ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p23_C7x0 : levelOK p23_T p23_K p23_P 6 (p23_D6.map Prod.fst) ((p23_D7.drop (0*64)).take 64) = true := by decide +kernel
theorem p23_I7 : LevelN p23_R p23_T 7 p23_D7 := levelStep p23_B p23_W p23_Q p23_I6 (chunks 64 p23_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p23_C7x0
  ))
theorem p23_L : LowN p23_R p23_T 8 := lowSearch p23_B p23_I7 (by decide +kernel)
def p25_T : Nat := 0xfffcf8a8fffcf8a8fffcf8a8fffcf8a8
def p25_R : List Nat := [0, 1, 2, 3, 4]
def p25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,2,18)]
theorem p25_B : baseOK p25_T p25_R p25_E = true := by decide +kernel
theorem p25_S0 : SliceN p25_R p25_T (0x55555555555555555555555555555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) p25_B p7_B p7_L (by decide +kernel)
def p25_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1, 2, 3, 4])]
theorem p25_Y : ∀ s ∈ p25_Z, SliceN p25_R p25_T s := by
  unfold p25_Z
  simp only [List.forall_mem_cons]
  exact ⟨p25_S0,by simp⟩
noncomputable def p25_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p25_P : List (Nat × Nat) := [(16,18),(4,5),(1,3),(2,3),(8,12),(1,5),(4,12),(17,25),(10,11),(2,18),(9,25)]
noncomputable def p25_K : List CutV := p25_C.map (mkCut p25_Z)
theorem p25_W : ∀ c ∈ p25_K, CutP p25_R p25_T c := cutsGood p25_Y (by decide +kernel)
theorem p25_Q : p25_P.all (sepOK p25_T) = true := by decide +kernel
def p25_D4 : List StD := []
theorem p25_I4 : LevelN p25_R p25_T 4 p25_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p25_D5 : List StD := [
([w1,w4,w2,w0,w3],dL 0x1,dS 0xb0a090807060504030201,dH 0x1ff01ff01ff01ff01ff01ff6f6e6601ff6d6c6b66ff6a696866ff68676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p25_C5x0 : levelOK p25_T p25_K p25_P 4 (p25_D4.map Prod.fst) ((p25_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p25_I5 : LevelN p25_R p25_T 5 p25_D5 := levelStep p25_B p25_W p25_Q p25_I4 (chunks 64 p25_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p25_C5x0
  ))
theorem p25_L : LowN p25_R p25_T 6 := lowSearch p25_B p25_I5 (by decide +kernel)
def p26_T : Nat := 0xfffcf0a0fffcf0a0fffcf0a0fffcf0a0
def p26_R : List Nat := [0, 1, 2, 3, 4]
def p26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,16,18),(2,1,5),(3,4,12),(4,2,18)]
theorem p26_B : baseOK p26_T p26_R p26_E = true := by decide +kernel
theorem p26_S0 : SliceN p26_R p26_T (0x55555555555555555555555555555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) p26_B p7_B p7_L (by decide +kernel)
def p26_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1, 2, 3, 4])]
theorem p26_Y : ∀ s ∈ p26_Z, SliceN p26_R p26_T s := by
  unfold p26_Z
  simp only [List.forall_mem_cons]
  exact ⟨p26_S0,by simp⟩
noncomputable def p26_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p26_P : List (Nat × Nat) := [(16,18),(4,5),(17,19),(6,7),(8,12)]
noncomputable def p26_K : List CutV := p26_C.map (mkCut p26_Z)
theorem p26_W : ∀ c ∈ p26_K, CutP p26_R p26_T c := cutsGood p26_Y (by decide +kernel)
theorem p26_Q : p26_P.all (sepOK p26_T) = true := by decide +kernel
def p26_D4 : List StD := []
theorem p26_I4 : LevelN p26_R p26_T 4 p26_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p26_D5 : List StD := [
([w1,w4,w2,w0,w3],dL 0x1,dS 0x504030201,dH 0x1ff01ff01ff01ff01ff01ff01ff01ff6901ff68676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p26_C5x0 : levelOK p26_T p26_K p26_P 4 (p26_D4.map Prod.fst) ((p26_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p26_I5 : LevelN p26_R p26_T 5 p26_D5 := levelStep p26_B p26_W p26_Q p26_I4 (chunks 64 p26_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p26_C5x0
  ))
theorem p26_L : LowN p26_R p26_T 6 := lowSearch p26_B p26_I5 (by decide +kernel)
def p27_T : Nat := 0xfffcf8f8fffcf8f8fffcf8f8fffcf8f8
def p27_R : List Nat := [0, 1, 2, 3, 4]
def p27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,16,24),(4,2,18)]
theorem p27_B : baseOK p27_T p27_R p27_E = true := by decide +kernel
def p27_Z : List SliceD := []
theorem p27_Y : ∀ s ∈ p27_Z, SliceN p27_R p27_T s := by intro s h; cases h
noncomputable def p27_C : List (Nat × List (Nat × Nat × Nat)) := []
def p27_P : List (Nat × Nat) := [(16,18),(1,3),(2,3),(1,4),(0,4),(3,10),(2,11),(9,24),(2,18),(2,4),(3,9),(1,11),(4,8),(0,12),(4,16),(10,18),(0,24)]
noncomputable def p27_K : List CutV := p27_C.map (mkCut p27_Z)
theorem p27_W : ∀ c ∈ p27_K, CutP p27_R p27_T c := cutsGood p27_Y (by decide +kernel)
theorem p27_Q : p27_P.all (sepOK p27_T) = true := by decide +kernel
def p27_D3 : List StD := []
theorem p27_I3 : LevelN p27_R p27_T 3 p27_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p27_D4 : List StD := [
([w1,w4,w2,w0,w3],dL 0x0,dS 0x11100f0e0d0c0b0a090807060504030201,dH 0x75746dff736d69ff727169ff6665ff706f65ff6e6965ff6d6c67ff6b6a67ff696867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p27_C4x0 : levelOK p27_T p27_K p27_P 3 (p27_D3.map Prod.fst) ((p27_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p27_I4 : LevelN p27_R p27_T 4 p27_D4 := levelStep p27_B p27_W p27_Q p27_I3 (chunks 64 p27_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p27_C4x0
  ))
theorem p27_L : LowN p27_R p27_T 5 := lowSearch p27_B p27_I4 (by decide +kernel)
def p29_T : Nat := 0xfcc8fcc8fcc8fcc8fcc8fcc8fcc8fcc8
def p29_R : List Nat := [0, 1, 2, 3]
def p29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,2,10)]
theorem p29_B : baseOK p29_T p29_R p29_E = true := by decide +kernel
theorem p29_S0 : SliceN p29_R p29_T (0x55555555555555555555555555555555,4,[1, 2, 3]) := mkSlice (w:=0) p29_B p5_B p5_L (by decide +kernel)
def p29_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1, 2, 3])]
theorem p29_Y : ∀ s ∈ p29_Z, SliceN p29_R p29_T s := by
  unfold p29_Z
  simp only [List.forall_mem_cons]
  exact ⟨p29_S0,by simp⟩
noncomputable def p29_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p29_P : List (Nat × Nat) := [(4,6)]
noncomputable def p29_K : List CutV := p29_C.map (mkCut p29_Z)
theorem p29_W : ∀ c ∈ p29_K, CutP p29_R p29_T c := cutsGood p29_Y (by decide +kernel)
theorem p29_Q : p29_P.all (sepOK p29_T) = true := by decide +kernel
def p29_D3 : List StD := []
theorem p29_I3 : LevelN p29_R p29_T 3 p29_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p29_D4 : List StD := [
([w1,w4,w2,w0],dL 0x1,dS 0x1,dH 0x1ff01ff01ff01ff01ff6501)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p29_C4x0 : levelOK p29_T p29_K p29_P 3 (p29_D3.map Prod.fst) ((p29_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p29_I4 : LevelN p29_R p29_T 4 p29_D4 := levelStep p29_B p29_W p29_Q p29_I3 (chunks 64 p29_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p29_C4x0
  ))
theorem p29_L : LowN p29_R p29_T 5 := lowSearch p29_B p29_I4 (by decide +kernel)
def p28_T : Nat := 0xfff0f0e0fff0f0e0fff0f0e0fff0f0e0
def p28_R : List Nat := [0, 1, 2, 3, 4]
def p28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,4,12),(4,4,20)]
theorem p28_B : baseOK p28_T p28_R p28_E = true := by decide +kernel
theorem p28_S0 : SliceN p28_R p28_T (0x55555555555555555555555555555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) p28_B p29_B p29_L (by decide +kernel)
def p28_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1, 2, 3, 4])]
theorem p28_Y : ∀ s ∈ p28_Z, SliceN p28_R p28_T s := by
  unfold p28_Z
  simp only [List.forall_mem_cons]
  exact ⟨p28_S0,by simp⟩
noncomputable def p28_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p28_P : List (Nat × Nat) := [(4,6),(4,5)]
noncomputable def p28_K : List CutV := p28_C.map (mkCut p28_Z)
theorem p28_W : ∀ c ∈ p28_K, CutP p28_R p28_T c := cutsGood p28_Y (by decide +kernel)
theorem p28_Q : p28_P.all (sepOK p28_T) = true := by decide +kernel
def p28_D4 : List StD := []
theorem p28_I4 : LevelN p28_R p28_T 4 p28_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p28_D5 : List StD := [
([w1,w4,w2,w0,w3],dL 0x1,dS 0x201,dH 0x1ff01ff01ff01ff01ff01ff01ff01ff01ff666501)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p28_C5x0 : levelOK p28_T p28_K p28_P 4 (p28_D4.map Prod.fst) ((p28_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p28_I5 : LevelN p28_R p28_T 5 p28_D5 := levelStep p28_B p28_W p28_Q p28_I4 (chunks 64 p28_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p28_C5x0
  ))
theorem p28_L : LowN p28_R p28_T 6 := lowSearch p28_B p28_I5 (by decide +kernel)
def p31_T : Nat := 0xf8a8f8a8f8a8f8a8f8a8f8a8f8a8f8a8
def p31_R : List Nat := [0, 1, 2, 3]
def p31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12)]
theorem p31_B : baseOK p31_T p31_R p31_E = true := by decide +kernel
def p31_Z : List SliceD := []
theorem p31_Y : ∀ s ∈ p31_Z, SliceN p31_R p31_T s := by intro s h; cases h
noncomputable def p31_C : List (Nat × List (Nat × Nat × Nat)) := []
def p31_P : List (Nat × Nat) := [(4,5),(1,3),(0,3),(2,3),(3,10),(2,11),(10,12),(1,5),(3,9),(1,11),(5,9),(0,12)]
noncomputable def p31_K : List CutV := p31_C.map (mkCut p31_Z)
theorem p31_W : ∀ c ∈ p31_K, CutP p31_R p31_T c := cutsGood p31_Y (by decide +kernel)
theorem p31_Q : p31_P.all (sepOK p31_T) = true := by decide +kernel
def p31_D2 : List StD := []
theorem p31_I2 : LevelN p31_R p31_T 2 p31_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p31_D3 : List StD := [
([w1,w4,w2,w0],dL 0x0,dS 0xc0b0a090807060504030201,dH 0x706f6cff6e6d66ff6c6b66ff6a6965ff6865ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p31_C3x0 : levelOK p31_T p31_K p31_P 2 (p31_D2.map Prod.fst) ((p31_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p31_I3 : LevelN p31_R p31_T 3 p31_D3 := levelStep p31_B p31_W p31_Q p31_I2 (chunks 64 p31_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p31_C3x0
  ))
theorem p31_L : LowN p31_R p31_T 4 := lowSearch p31_B p31_I3 (by decide +kernel)
def p30_T : Nat := 0xffc0eec0ffc0eec0ffc0eec0ffc0eec0
def p30_R : List Nat := [0, 1, 2, 3, 4]
def p30_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,8,24)]
theorem p30_B : baseOK p30_T p30_R p30_E = true := by decide +kernel
theorem p30_S0 : SliceN p30_R p30_T (0x55555555555555555555555555555555,4,[1, 2, 3, 4]) := mkSlice (w:=0) p30_B p31_B p31_L (by decide +kernel)
def p30_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1, 2, 3, 4])]
theorem p30_Y : ∀ s ∈ p30_Z, SliceN p30_R p30_T s := by
  unfold p30_Z
  simp only [List.forall_mem_cons]
  exact ⟨p30_S0,by simp⟩
noncomputable def p30_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p30_P : List (Nat × Nat) := [(4,6),(5,6),(4,7),(2,6),(3,6),(2,7),(2,10),(1,9),(8,9)]
noncomputable def p30_K : List CutV := p30_C.map (mkCut p30_Z)
theorem p30_W : ∀ c ∈ p30_K, CutP p30_R p30_T c := cutsGood p30_Y (by decide +kernel)
theorem p30_Q : p30_P.all (sepOK p30_T) = true := by decide +kernel
def p30_D3 : List StD := []
theorem p30_I3 : LevelN p30_R p30_T 3 p30_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p30_D4 : List StD := [
([w1,w4,w2,w0,w3],dL 0x1,dS 0x90807060504030201,dH 0x1ff01ff01ff01ff01ff01ff6d01ff6c6bff6a6968ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p30_C4x0 : levelOK p30_T p30_K p30_P 3 (p30_D3.map Prod.fst) ((p30_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p30_I4 : LevelN p30_R p30_T 4 p30_D4 := levelStep p30_B p30_W p30_Q p30_I3 (chunks 64 p30_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p30_C4x0
  ))
theorem p30_L : LowN p30_R p30_T 5 := lowSearch p30_B p30_I4 (by decide +kernel)
def p24_T : Nat := 0xfffffff0ffc0eec0fffffff0ffc0eec0
def p24_R : List Nat := [0, 1, 2, 3, 4, 5]
def p24_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,8,24),(5,4,36)]
theorem p24_B : baseOK p24_T p24_R p24_E = true := by decide +kernel
theorem p24_S0 : SliceN p24_R p24_T (0x55555555555555555555555555555555,6,[1, 2, 3, 4, 5]) := mkSlice (w:=0) p24_B p25_B p25_L (by decide +kernel)
theorem p24_S1 : SliceN p24_R p24_T (0x33333333333333333333333333333333,6,[0, 2, 3, 4, 5]) := mkSlice (w:=0) p24_B p26_B p26_L (by decide +kernel)
theorem p24_S2 : SliceN p24_R p24_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4, 5]) := mkSlice (w:=1) p24_B p27_B p27_L (by decide +kernel)
theorem p24_S3 : SliceN p24_R p24_T (0x550055005500550055005500550055,4,[1, 2, 4, 5]) := mkSlice (w:=0) p24_B p19_B p19_L (by decide +kernel)
theorem p24_S4 : SliceN p24_R p24_T (0xffff000000000000ffff,4,[0, 1, 2, 3]) := mkSlice (w:=0) p24_B p22_B p22_L (by decide +kernel)
theorem p24_S5 : SliceN p24_R p24_T (0xaa00aa00aa00aa00aa00aa00aa00aa,4,[1, 2, 4, 5]) := mkSlice (w:=1) p24_B p19_B p19_L (by decide +kernel)
theorem p24_S6 : SliceN p24_R p24_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0, 1, 3, 4, 5]) := mkSlice (w:=0) p24_B p28_B p28_L (by decide +kernel)
theorem p24_S7 : SliceN p24_R p24_T (0xffffffff00000000ffffffff,5,[0, 1, 2, 3, 4]) := mkSlice (w:=0) p24_B p30_B p30_L (by decide +kernel)
theorem p24_S8 : SliceN p24_R p24_T (0x555555550000000055555555,4,[1, 2, 3, 4]) := mkSlice (w:=0) p24_B p31_B p31_L (by decide +kernel)
theorem p24_S9 : SliceN p24_R p24_T (0x11111111111111111111111111111111,5,[2, 3, 4, 5]) := mkSlice (w:=0) p24_B p7_B p7_L (by decide +kernel)
theorem p24_S10 : SliceN p24_R p24_T (0xffff0000ffff0000ffff0000ffff,5,[0, 1, 2, 3, 5]) := mkSlice (w:=0) p24_B p16_B p16_L (by decide +kernel)
def p24_Z : List SliceD := [(0x55555555555555555555555555555555,6,[1, 2, 3, 4, 5]),(0x33333333333333333333333333333333,6,[0, 2, 3, 4, 5]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4, 5]),(0x550055005500550055005500550055,4,[1, 2, 4, 5]),(0xffff000000000000ffff,4,[0, 1, 2, 3]),(0xaa00aa00aa00aa00aa00aa00aa00aa,4,[1, 2, 4, 5]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0, 1, 3, 4, 5]),(0xffffffff00000000ffffffff,5,[0, 1, 2, 3, 4]),(0x555555550000000055555555,4,[1, 2, 3, 4]),(0x11111111111111111111111111111111,5,[2, 3, 4, 5]),(0xffff0000ffff0000ffff0000ffff,5,[0, 1, 2, 3, 5])]
theorem p24_Y : ∀ s ∈ p24_Z, SliceN p24_R p24_T s := by
  unfold p24_Z
  simp only [List.forall_mem_cons]
  exact ⟨p24_S0,p24_S1,p24_S2,p24_S3,p24_S4,p24_S5,p24_S6,p24_S7,p24_S8,p24_S9,p24_S10,by simp⟩
noncomputable def p24_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2,dC 0x3010402,dC 0x3,dC 0x4,dC 0x4010202,dC 0x5,dC 0x6,dC 0x4010207,dC 0x8,dC 0x5010202,dC 0x9,dC 0x5010201,dC 0x6010205020207,dC 0xa,dC 0x5020207,dC 0x7,dC 0x3020202,dC 0x3020201,dC 0xb,dC 0x4030201,dC 0x5030201]
def p24_P : List (Nat × Nat) := [(5,6),(12,13),(8,9),(8,10),(2,6),(20,22),(18,48),(4,36),(4,9),(0,9),(18,22),(0,36),(10,18),(16,24),(9,32),(32,48),(16,48),(8,24),(8,40),(32,36),(32,40),(11,32),(4,13),(12,28),(16,25),(32,41),(2,10),(33,48),(35,50),(5,13),(5,36),(19,50),(3,7),(20,24),(9,33),(18,49),(5,7)]
noncomputable def p24_K : List CutV := p24_C.map (mkCut p24_Z)
theorem p24_W : ∀ c ∈ p24_K, CutP p24_R p24_T c := cutsGood p24_Y (by decide +kernel)
theorem p24_Q : p24_P.all (sepOK p24_T) = true := by decide +kernel
def p24_D3 : List StD := []
theorem p24_I3 : LevelN p24_R p24_T 3 p24_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p24_D4 : List StD := [
([w2,w0,w3,w12,w6],dL 0x0,dS 0x71012010403020b0a0905,dH 0x6f69ff6e6d6bff6f69ff6c6b67ff6f6967ff6e6d67ff6c6b65ff6a6965ff6865ff676665),
([w30,w4,w2,w0,w5],dL 0x0,dS 0x151405091107100d0a02030401,dH 0x7169ff706f6dff6f6e69ff6d6c65ff6665ff6665ff6b67ff6a6967ff6867ff6665),
([w1,w7,w3,w6,w8],dL 0x0,dS 0x1e0614230b09070401101c022105,dH 0x716bff726cff716b69ff7065ff6f6b65ff6e65ff6d6c67ff6b6a67ff696867ff6665),
([w1,w0,w31,w3,w5],dL 0x0,dS 0x12140623050720101c0204011e0e,dH 0x726bff7168ff7068ff6f6d65ff6665ff6e6865ff6d6c69ff6b6a69ff696867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p24_C4x0 : levelOK p24_T p24_K p24_P 3 (p24_D3.map Prod.fst) ((p24_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p24_I4 : LevelN p24_R p24_T 4 p24_D4 := levelStep p24_B p24_W p24_Q p24_I3 (chunks 64 p24_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p24_C4x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p24_D5 : List StD := [
([w4,w2,w0,w3,w25,w5],dL 0x0,dS 0x11100f0e0d0c0b0a09050807060104,dH 0x7369ff7369ff72ff716c69ff706cff706f6cff6e6a69ff6d6aff6d6aff6c6b6aff696865ff6665ff6765ff6665ff6665),
([w4,w2,w0,w3,w5,w12],dL 0x0,dS 0x802151012140b0a090513060104,dH 0x72ff716eff6f6e68ff706bff706b68ff6f6e6bff6d69ff6d6968ff6c69ff6b6a69ff6665ff6865ff6765ff6665ff6665),
([w13,w2,w0,w3,w5,w6],dL 0x0,dS 0x816140b0a090501040710120e0203,dH 0x73ff6968ff6968ff6c6bff726f6aff6968ff6c6bff716d6aff706d68ff6f6e6dff6c6b65ff6a65ff696865ff67ff6665),
([w2,w0,w3,w5,w6,w26],dL 0xf00e,dS 0x1f1012150201140b0e1e05,dH 0x2ff02ff6fff6e6d6bff6e6d6aff6e6dff6766ff6c66ff6c66ff6766ff6b6501ff6a6501ff6965ff6865ff676665),
([w1,w0,w7,w3,w5,w6],dL 0x0,dS 0x812140b060e04010720101c0221051e22,dH 0x75ff716fff746bff6f67ff7367ff7267ff716f65ff6d65ff6665ff70ff6f6e69ff6d6c69ff6b6a69ff6867ff6665),
([w27,w1,w0,w3,w5,w6],dL 0x0,dS 0x81206010720101c0904140b0e15052102,dH 0x75ff746fff746fff6968ff6968ff6968ff737265ff717065ff6f6e65ff6d6865ff6cff6b66ff6a66ff696866ff676665),
([w1,w2,w0,w3,w6,w8],dL 0x7,dS 0xe1406180524070401101c16150203,dH 0x716cff6d01ff716cff73ff716cff706a67ff726f6dff716f6cff706aff6f67ff6e6d65ff6c6b65ff6a6965ff686765ff6665),
([w28,w1,w0,w7,w3,w5],dL 0x0,dS 0xb131b1f101c0221051e22070806142504,dH 0x6a69ff6a69ff756dff7469ff6c6bff73ff726f69ff71706fff6e6dff6c6bff6a6965ff6865ff67ff6665ff6665),
([w1,w4,w7,w3,w5,w8],dL 0x8,dS 0x1e120b06142213101c1a05020401,dH 0x1ff726dff716c6bff6e68ff6e68ff7068ff6f6d66ff6c66ff6f66ff6e68ff6d01ff6c6701ff6b6a67ff696867ff676665),
([w29,w1,w4,w2,w0,w5],dL 0x0,dS 0x15140522071120190e03011806041c0210,dH 0x756dff747370ff73726dff717068ff6968ff6968ff706f66ff6e6d66ff6c66ff6b6866ff6a65ff6a65ff6a65ff696865ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p24_C5x0 : levelOK p24_T p24_K p24_P 4 (p24_D4.map Prod.fst) ((p24_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p24_I5 : LevelN p24_R p24_T 5 p24_D5 := levelStep p24_B p24_W p24_Q p24_I4 (chunks 64 p24_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p24_C5x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p24_D6 : List StD := [
([w13,w4,w2,w0,w3,w5],dL 0x5001004003,dS 0x10111a1914080b18170a070613120305040201,dH 0x77766b6aff756e04ff746e04ff73726b68ff71706a68ff6f6e6804ff6d6501ff6c6501ff676501ff676501ff6b6602ff6a6602ff0302ff69686602ff67666501),
([w4,w2,w0,w3,w32,w5],dL 0x9008007006004,dS 0x1110130b1e07021d1c1b0e06050414,dH 0x710301ff73716b03ff720301ff710403ff6a0401ff690403ff650503ff650501ff700503ff6f696504ff6e0302ff6d660201ff6c6b6866ff6a696866ff68676665),
([w4,w2,w0,w3,w5,w33],dL 0xc00800b00400a,dS 0x80f030b181e02201f1d101b0e06050414,dH 0x7505ff6f0502ff6e6d01ff690402ff740401ff6a6904ff736f02ff6e6d01ff72716b65ff70696504ff6f660302ff6e6d6601ff6c6b6866ff6a696866ff68676665),
([w1,w2,w0,w3,w5,w6],dL 0x201000700d,dS 0x40715101206140b1e01201c0a0e02210305,dH 0x402ff737202ff737202ff76747169ff757402ff737202ff716503ff700302ff6f0302ff6e696503ff6d6601ff6c0201ff6b0201ff6a696601ff68676665),
([w1,w4,w0,w7,w3,w5],dL 0x11008005013012,dS 0x14110b1210131e0706050922250204,dH 0x72706f6eff73726e6aff71706f6aff6e6803ff6d6803ff0503ff6c6501ff6b6501ff6a6501ff650301ff0402ff0402ff660402ff6968660302ff67666501),
([w1,w4,w2,w0,w3,w14,w5],dL 0x15008,dS 0x1113150c0b0518220807250612190e03020401,dH 0x766fff776f6bff01ff7601ff75ff6b01ff74726fff7372ff716bff706901ff6f6e66ff6d66ff6c66ff6601ff6c66ff0201ff0201ff6b6701ff6a6967ff6867ff676665),
([w1,w4,w2,w0,w3,w5,w8],dL 0x7016008,dS 0xe0514180613101c1a1503020401,dH 0x1ff6c03ff6f6d6cff72ff6d01ff6f01ff7170ff71706dff6f6cff6901ff6e66ff6d66ff6e66ff6601ff6e66ff0201ff6d6701ff6c6b67ff6a6967ff6867ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p24_C6x0 : levelOK p24_T p24_K p24_P 5 (p24_D5.map Prod.fst) ((p24_D6.drop (0*64)).take 64) = true := by decide +kernel
theorem p24_I6 : LevelN p24_R p24_T 6 p24_D6 := levelStep p24_B p24_W p24_Q p24_I5 (chunks 64 p24_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p24_C6x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p24_D7 : List StD := [
([w1,w4,w2,w0,w3,w5],dL 0x700a005014011002001,dS 0x1115130e1210140b051e0704061f1c0a030201,dH 0x7773720704ff76756e0605ff7473720504ff716f03ff706f03ff6f6e03ff6d6b02ff6c6b02ff6c6b02ff6c6b02ff6a6601ff696601ff686601ff676601ff650201)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p24_C7x0 : levelOK p24_T p24_K p24_P 6 (p24_D6.map Prod.fst) ((p24_D7.drop (0*64)).take 64) = true := by decide +kernel
theorem p24_I7 : LevelN p24_R p24_T 7 p24_D7 := levelStep p24_B p24_W p24_Q p24_I6 (chunks 64 p24_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p24_C7x0
  ))
theorem p24_L : LowN p24_R p24_T 8 := lowSearch p24_B p24_I7 (by decide +kernel)
def p33_T : Nat := 0xfcf0c800fcf0c800fcf0c800fcf0c800
def p33_R : List Nat := [0, 1, 2, 3, 4]
def p33_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,10,14),(3,3,11),(4,4,20)]
theorem p33_B : baseOK p33_T p33_R p33_E = true := by decide +kernel
theorem p33_S0 : SliceN p33_R p33_T (0x55555555555555555555555555555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) p33_B p4_B p4_L (by decide +kernel)
def p33_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1, 2, 3, 4])]
theorem p33_Y : ∀ s ∈ p33_Z, SliceN p33_R p33_T s := by
  unfold p33_Z
  simp only [List.forall_mem_cons]
  exact ⟨p33_S0,by simp⟩
noncomputable def p33_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p33_P : List (Nat × Nat) := [(12,14)]
noncomputable def p33_K : List CutV := p33_C.map (mkCut p33_Z)
theorem p33_W : ∀ c ∈ p33_K, CutP p33_R p33_T c := cutsGood p33_Y (by decide +kernel)
theorem p33_Q : p33_P.all (sepOK p33_T) = true := by decide +kernel
def p33_D4 : List StD := []
theorem p33_I4 : LevelN p33_R p33_T 4 p33_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p33_D5 : List StD := [
([w1,w4,w2,w0,w3],dL 0x1,dS 0x1,dH 0x1ff01ff01ff01ff01ff01ff01ff01ff01ff6501)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p33_C5x0 : levelOK p33_T p33_K p33_P 4 (p33_D4.map Prod.fst) ((p33_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p33_I5 : LevelN p33_R p33_T 5 p33_D5 := levelStep p33_B p33_W p33_Q p33_I4 (chunks 64 p33_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p33_C5x0
  ))
theorem p33_L : LowN p33_R p33_T 6 := lowSearch p33_B p33_I5 (by decide +kernel)
def p32_T : Nat := 0xfff0ff00f0e00000fff0ff00f0e00000
def p32_R : List Nat := [0, 1, 2, 3, 4, 5]
def p32_E : List (Nat × Nat × Nat) := [(0,20,21),(1,20,22),(2,17,21),(3,20,28),(4,5,21),(5,8,40)]
theorem p32_B : baseOK p32_T p32_R p32_E = true := by decide +kernel
theorem p32_S0 : SliceN p32_R p32_T (0x55555555555555555555555555555555,6,[1, 2, 3, 4, 5]) := mkSlice (w:=0) p32_B p33_B p33_L (by decide +kernel)
def p32_Z : List SliceD := [(0x55555555555555555555555555555555,6,[1, 2, 3, 4, 5])]
theorem p32_Y : ∀ s ∈ p32_Z, SliceN p32_R p32_T s := by
  unfold p32_Z
  simp only [List.forall_mem_cons]
  exact ⟨p32_S0,by simp⟩
noncomputable def p32_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p32_P : List (Nat × Nat) := [(20,22),(20,21)]
noncomputable def p32_K : List CutV := p32_C.map (mkCut p32_Z)
theorem p32_W : ∀ c ∈ p32_K, CutP p32_R p32_T c := cutsGood p32_Y (by decide +kernel)
theorem p32_Q : p32_P.all (sepOK p32_T) = true := by decide +kernel
def p32_D5 : List StD := []
theorem p32_I5 : LevelN p32_R p32_T 5 p32_D5 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p32_D6 : List StD := [
([w1,w4,w2,w0,w3,w5],dL 0x1,dS 0x201,dH 0x1ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff666501)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p32_C6x0 : levelOK p32_T p32_K p32_P 5 (p32_D5.map Prod.fst) ((p32_D6.drop (0*64)).take 64) = true := by decide +kernel
theorem p32_I6 : LevelN p32_R p32_T 6 p32_D6 := levelStep p32_B p32_W p32_Q p32_I5 (chunks 64 p32_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p32_C6x0
  ))
theorem p32_L : LowN p32_R p32_T 7 := lowSearch p32_B p32_I6 (by decide +kernel)
def p35_T : Nat := 0xfff0ea00fff0ea00fff0ea00fff0ea00
def p35_R : List Nat := [0, 1, 2, 3, 4]
def p35_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,1,9),(4,4,20)]
theorem p35_B : baseOK p35_T p35_R p35_E = true := by decide +kernel
theorem p35_S0 : SliceN p35_R p35_T (0x55555555555555555555555555555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) p35_B p6_B p6_L (by decide +kernel)
def p35_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1, 2, 3, 4])]
theorem p35_Y : ∀ s ∈ p35_Z, SliceN p35_R p35_T s := by
  unfold p35_Z
  simp only [List.forall_mem_cons]
  exact ⟨p35_S0,by simp⟩
noncomputable def p35_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p35_P : List (Nat × Nat) := [(12,14),(8,9)]
noncomputable def p35_K : List CutV := p35_C.map (mkCut p35_Z)
theorem p35_W : ∀ c ∈ p35_K, CutP p35_R p35_T c := cutsGood p35_Y (by decide +kernel)
theorem p35_Q : p35_P.all (sepOK p35_T) = true := by decide +kernel
def p35_D4 : List StD := []
theorem p35_I4 : LevelN p35_R p35_T 4 p35_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p35_D5 : List StD := [
([w1,w4,w2,w0,w3],dL 0x1,dS 0x201,dH 0x1ff01ff01ff01ff01ff01ff01ff01ff01ff666501)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p35_C5x0 : levelOK p35_T p35_K p35_P 4 (p35_D4.map Prod.fst) ((p35_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p35_I5 : LevelN p35_R p35_T 5 p35_D5 := levelStep p35_B p35_W p35_Q p35_I4 (chunks 64 p35_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p35_C5x0
  ))
theorem p35_L : LowN p35_R p35_T 6 := lowSearch p35_B p35_I5 (by decide +kernel)
def p34_T : Nat := 0xffffffaafcec0000ffffffaafcec0000
def p34_R : List Nat := [0, 1, 2, 3, 4, 5]
def p34_E : List (Nat × Nat × Nat) := [(0,20,21),(1,16,18),(2,17,21),(3,20,28),(4,2,18),(5,1,33)]
theorem p34_B : baseOK p34_T p34_R p34_E = true := by decide +kernel
theorem p34_S0 : SliceN p34_R p34_T (0x55555555555555555555555555555555,6,[1, 2, 3, 4, 5]) := mkSlice (w:=0) p34_B p35_B p35_L (by decide +kernel)
def p34_Z : List SliceD := [(0x55555555555555555555555555555555,6,[1, 2, 3, 4, 5])]
theorem p34_Y : ∀ s ∈ p34_Z, SliceN p34_R p34_T s := by
  unfold p34_Z
  simp only [List.forall_mem_cons]
  exact ⟨p34_S0,by simp⟩
noncomputable def p34_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p34_P : List (Nat × Nat) := [(16,18),(20,21),(17,19),(34,35),(24,28),(17,21),(20,28)]
noncomputable def p34_K : List CutV := p34_C.map (mkCut p34_Z)
theorem p34_W : ∀ c ∈ p34_K, CutP p34_R p34_T c := cutsGood p34_Y (by decide +kernel)
theorem p34_Q : p34_P.all (sepOK p34_T) = true := by decide +kernel
def p34_D5 : List StD := []
theorem p34_I5 : LevelN p34_R p34_T 5 p34_D5 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p34_D6 : List StD := [
([w1,w4,w2,w0,w3,w5],dL 0x1,dS 0x7060504030201,dH 0x1ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff6b6601ff6a696866ff68676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p34_C6x0 : levelOK p34_T p34_K p34_P 5 (p34_D5.map Prod.fst) ((p34_D6.drop (0*64)).take 64) = true := by decide +kernel
theorem p34_I6 : LevelN p34_R p34_T 6 p34_D6 := levelStep p34_B p34_W p34_Q p34_I5 (chunks 64 p34_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p34_C6x0
  ))
theorem p34_L : LowN p34_R p34_T 7 := lowSearch p34_B p34_I6 (by decide +kernel)
def p36_T : Nat := 0xfffcff88fcfc0000fffcff88fcfc0000
def p36_R : List Nat := [0, 1, 2, 3, 4, 5]
def p36_E : List (Nat × Nat × Nat) := [(0,34,35),(1,16,18),(2,16,20),(3,32,40),(4,2,18),(5,3,35)]
theorem p36_B : baseOK p36_T p36_R p36_E = true := by decide +kernel
def p36_Z : List SliceD := []
theorem p36_Y : ∀ s ∈ p36_Z, SliceN p36_R p36_T s := by intro s h; cases h
noncomputable def p36_C : List (Nat × List (Nat × Nat × Nat)) := []
def p36_P : List (Nat × Nat) := [(16,18),(17,18),(16,19),(16,20),(17,20),(16,21),(34,35),(33,40),(32,40),(3,18),(2,18),(8,40),(2,35),(35,37),(18,24),(4,20),(3,35),(20,24),(7,35),(10,18),(18,34)]
noncomputable def p36_K : List CutV := p36_C.map (mkCut p36_Z)
theorem p36_W : ∀ c ∈ p36_K, CutP p36_R p36_T c := cutsGood p36_Y (by decide +kernel)
theorem p36_Q : p36_P.all (sepOK p36_T) = true := by decide +kernel
def p36_D4 : List StD := []
theorem p36_I4 : LevelN p36_R p36_T 4 p36_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p36_D5 : List StD := [
([w1,w4,w2,w0,w3,w5],dL 0x0,dS 0x1514131211100f0e0d0c0b0a090807060504030201,dH 0x79706fff7570ff786f6dff777068ff746fff766d68ff757065ff746fff736d65ff726865ff71706bff6f6e6bff6d6c6bff6a6968ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p36_C5x0 : levelOK p36_T p36_K p36_P 4 (p36_D4.map Prod.fst) ((p36_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p36_I5 : LevelN p36_R p36_T 5 p36_D5 := levelStep p36_B p36_W p36_Q p36_I4 (chunks 64 p36_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p36_C5x0
  ))
theorem p36_L : LowN p36_R p36_T 6 := lowSearch p36_B p36_I5 (by decide +kernel)
def p38_T : Nat := 0xfcf08800fcf08800fcf08800fcf08800
def p38_R : List Nat := [0, 1, 2, 3, 4]
def p38_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,16,20),(3,3,11),(4,4,20)]
theorem p38_B : baseOK p38_T p38_R p38_E = true := by decide +kernel
theorem p38_S0 : SliceN p38_R p38_T (0xcccccccccccccccccccccccccccccccc,4,[0, 2, 3, 4]) := mkSlice (w:=2) p38_B p17_B p17_L (by decide +kernel)
def p38_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0, 2, 3, 4])]
theorem p38_Y : ∀ s ∈ p38_Z, SliceN p38_R p38_T s := by
  unfold p38_Z
  simp only [List.forall_mem_cons]
  exact ⟨p38_S0,by simp⟩
noncomputable def p38_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p38_P : List (Nat × Nat) := [(24,26),(9,11),(10,11),(11,14),(10,15),(18,26),(2,11),(5,20),(4,20),(11,13),(9,15)]
noncomputable def p38_K : List CutV := p38_C.map (mkCut p38_Z)
theorem p38_W : ∀ c ∈ p38_K, CutP p38_R p38_T c := cutsGood p38_Y (by decide +kernel)
theorem p38_Q : p38_P.all (sepOK p38_T) = true := by decide +kernel
def p38_D3 : List StD := []
theorem p38_I3 : LevelN p38_R p38_T 3 p38_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p38_D4 : List StD := [
([w1,w4,w2,w0,w3],dL 0x1,dS 0xb0a090807060504030201,dH 0x1ff01ff01ff01ff01ff6f6e65ff6d6c67ff6b6a67ff696867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p38_C4x0 : levelOK p38_T p38_K p38_P 3 (p38_D3.map Prod.fst) ((p38_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p38_I4 : LevelN p38_R p38_T 4 p38_D4 := levelStep p38_B p38_W p38_Q p38_I3 (chunks 64 p38_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p38_C4x0
  ))
theorem p38_L : LowN p38_R p38_T 5 := lowSearch p38_B p38_I4 (by decide +kernel)
def p40_T : Nat := 0xeea0eea0eea0eea0eea0eea0eea0eea0
def p40_R : List Nat := [0, 1, 2, 3]
def p40_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,1,9)]
theorem p40_B : baseOK p40_T p40_R p40_E = true := by decide +kernel
def p40_Z : List SliceD := []
theorem p40_Y : ∀ s ∈ p40_Z, SliceN p40_R p40_T s := by intro s h; cases h
noncomputable def p40_C : List (Nat × List (Nat × Nat × Nat)) := []
def p40_P : List (Nat × Nat) := [(4,5),(5,6),(4,7),(8,9),(1,5),(3,5),(1,7),(1,9),(3,9),(0,10),(6,10)]
noncomputable def p40_K : List CutV := p40_C.map (mkCut p40_Z)
theorem p40_W : ∀ c ∈ p40_K, CutP p40_R p40_T c := cutsGood p40_Y (by decide +kernel)
theorem p40_Q : p40_P.all (sepOK p40_T) = true := by decide +kernel
def p40_D2 : List StD := []
theorem p40_I2 : LevelN p40_R p40_T 2 p40_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p40_D3 : List StD := [
([w1,w4,w2,w0],dL 0x0,dS 0xb0a090807060504030201,dH 0x6f6c69ff6e6d6cff6b6a69ff6865ff6865ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p40_C3x0 : levelOK p40_T p40_K p40_P 2 (p40_D2.map Prod.fst) ((p40_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p40_I3 : LevelN p40_R p40_T 3 p40_D3 := levelStep p40_B p40_W p40_Q p40_I2 (chunks 64 p40_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p40_C3x0
  ))
theorem p40_L : LowN p40_R p40_T 4 := lowSearch p40_B p40_I3 (by decide +kernel)
def p39_T : Nat := 0xfcfc8800fcfc8800fcfc8800fcfc8800
def p39_R : List Nat := [0, 1, 2, 3, 4]
def p39_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,16,20),(3,3,11),(4,2,18)]
theorem p39_B : baseOK p39_T p39_R p39_E = true := by decide +kernel
theorem p39_S0 : SliceN p39_R p39_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1, 2, 3, 4]) := mkSlice (w:=1) p39_B p40_B p40_L (by decide +kernel)
def p39_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1, 2, 3, 4])]
theorem p39_Y : ∀ s ∈ p39_Z, SliceN p39_R p39_T s := by
  unfold p39_Z
  simp only [List.forall_mem_cons]
  exact ⟨p39_S0,by simp⟩
noncomputable def p39_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p39_P : List (Nat × Nat) := [(16,18),(9,11),(10,11),(11,14),(10,15)]
noncomputable def p39_K : List CutV := p39_C.map (mkCut p39_Z)
theorem p39_W : ∀ c ∈ p39_K, CutP p39_R p39_T c := cutsGood p39_Y (by decide +kernel)
theorem p39_Q : p39_P.all (sepOK p39_T) = true := by decide +kernel
def p39_D3 : List StD := []
theorem p39_I3 : LevelN p39_R p39_T 3 p39_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p39_D4 : List StD := [
([w1,w4,w2,w0,w3],dL 0x1,dS 0x504030201,dH 0x1ff01ff01ff01ff01ff01ff01ff01ff696867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p39_C4x0 : levelOK p39_T p39_K p39_P 3 (p39_D3.map Prod.fst) ((p39_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p39_I4 : LevelN p39_R p39_T 4 p39_D4 := levelStep p39_B p39_W p39_Q p39_I3 (chunks 64 p39_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p39_C4x0
  ))
theorem p39_L : LowN p39_R p39_T 5 := lowSearch p39_B p39_I4 (by decide +kernel)
def p41_T : Nat := 0xfffacc00fffacc00fffacc00fffacc00
def p41_R : List Nat := [0, 1, 2, 3, 4]
def p41_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,16,20),(3,2,10),(4,1,17)]
theorem p41_B : baseOK p41_T p41_R p41_E = true := by decide +kernel
theorem p41_S0 : SliceN p41_R p41_T (0x55555555555555555555555555555555,4,[1, 2, 3, 4]) := mkSlice (w:=0) p41_B p17_B p17_L (by decide +kernel)
def p41_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1, 2, 3, 4])]
theorem p41_Y : ∀ s ∈ p41_Z, SliceN p41_R p41_T s := by
  unfold p41_Z
  simp only [List.forall_mem_cons]
  exact ⟨p41_S0,by simp⟩
noncomputable def p41_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p41_P : List (Nat × Nat) := [(8,10),(9,10),(8,11),(16,17)]
noncomputable def p41_K : List CutV := p41_C.map (mkCut p41_Z)
theorem p41_W : ∀ c ∈ p41_K, CutP p41_R p41_T c := cutsGood p41_Y (by decide +kernel)
theorem p41_Q : p41_P.all (sepOK p41_T) = true := by decide +kernel
def p41_D3 : List StD := []
theorem p41_I3 : LevelN p41_R p41_T 3 p41_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p41_D4 : List StD := [
([w1,w4,w2,w0,w3],dL 0x1,dS 0x4030201,dH 0x1ff01ff01ff01ff01ff01ff01ff01ff6801ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p41_C4x0 : levelOK p41_T p41_K p41_P 3 (p41_D3.map Prod.fst) ((p41_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p41_I4 : LevelN p41_R p41_T 4 p41_D4 := levelStep p41_B p41_W p41_Q p41_I3 (chunks 64 p41_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p41_C4x0
  ))
theorem p41_L : LowN p41_R p41_T 5 := lowSearch p41_B p41_I4 (by decide +kernel)
def p42_T : Nat := 0xfcf8cc00fcf8cc00fcf8cc00fcf8cc00
def p42_R : List Nat := [0, 1, 2, 3, 4]
def p42_E : List (Nat × Nat × Nat) := [(0,18,19),(1,8,10),(2,16,20),(3,2,10),(4,3,19)]
theorem p42_B : baseOK p42_T p42_R p42_E = true := by decide +kernel
def p42_Z : List SliceD := []
theorem p42_Y : ∀ s ∈ p42_Z, SliceN p42_R p42_T s := by intro s h; cases h
noncomputable def p42_C : List (Nat × List (Nat × Nat × Nat)) := []
def p42_P : List (Nat × Nat) := [(8,10),(9,10),(8,11),(18,19),(17,20),(16,20),(3,10),(2,10),(4,20),(2,19),(10,12),(17,19),(6,10),(3,19),(10,18)]
noncomputable def p42_K : List CutV := p42_C.map (mkCut p42_Z)
theorem p42_W : ∀ c ∈ p42_K, CutP p42_R p42_T c := cutsGood p42_Y (by decide +kernel)
theorem p42_Q : p42_P.all (sepOK p42_T) = true := by decide +kernel
def p42_D3 : List StD := []
theorem p42_I3 : LevelN p42_R p42_T 3 p42_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p42_D4 : List StD := [
([w1,w4,w2,w0,w3],dL 0x0,dS 0xf0e0d0c0b0a090807060504030201,dH 0x736d6cff726dff716c6aff7065ff7065ff6f6a65ff6e6d68ff6c6b68ff6a6968ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p42_C4x0 : levelOK p42_T p42_K p42_P 3 (p42_D3.map Prod.fst) ((p42_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p42_I4 : LevelN p42_R p42_T 4 p42_D4 := levelStep p42_B p42_W p42_Q p42_I3 (chunks 64 p42_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p42_C4x0
  ))
theorem p42_L : LowN p42_R p42_T 5 := lowSearch p42_B p42_I4 (by decide +kernel)
def p37_T : Nat := 0xfff0ffa0c0c00000fff0ffa0c0c00000
def p37_R : List Nat := [0, 1, 2, 3, 4, 5]
def p37_E : List (Nat × Nat × Nat) := [(0,36,37),(1,20,22),(2,18,22),(3,32,40),(4,6,22),(5,5,37)]
theorem p37_B : baseOK p37_T p37_R p37_E = true := by decide +kernel
theorem p37_S0 : SliceN p37_R p37_T (0x55555555555555555555555555555555,5,[1, 2, 3, 4, 5]) := mkSlice (w:=0) p37_B p38_B p38_L (by decide +kernel)
theorem p37_S1 : SliceN p37_R p37_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4, 5]) := mkSlice (w:=1) p37_B p39_B p39_L (by decide +kernel)
theorem p37_S2 : SliceN p37_R p37_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0, 1, 3, 4, 5]) := mkSlice (w:=4) p37_B p41_B p41_L (by decide +kernel)
theorem p37_S3 : SliceN p37_R p37_T (0x55550000555500005555000055550000,4,[1, 2, 3, 5]) := mkSlice (w:=16) p37_B p19_B p19_L (by decide +kernel)
theorem p37_S4 : SliceN p37_R p37_T (0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4, 5]) := mkSlice (w:=2) p37_B p42_B p42_L (by decide +kernel)
theorem p37_S5 : SliceN p37_R p37_T (0xff00ff00ff00ff00ff00ff00ff00ff,5,[0, 1, 2, 4, 5]) := mkSlice (w:=0) p37_B p12_B p12_L (by decide +kernel)
def p37_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1, 2, 3, 4, 5]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4, 5]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0, 1, 3, 4, 5]),(0x55550000555500005555000055550000,4,[1, 2, 3, 5]),(0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4, 5]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0, 1, 2, 4, 5])]
theorem p37_Y : ∀ s ∈ p37_Z, SliceN p37_R p37_T s := by
  unfold p37_Z
  simp only [List.forall_mem_cons]
  exact ⟨p37_S0,p37_S1,p37_S2,p37_S3,p37_S4,p37_S5,by simp⟩
noncomputable def p37_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2,dC 0x3,dC 0x4,dC 0x5,dC 0x6]
def p37_P : List (Nat × Nat) := [(20,22),(36,37),(21,23),(38,39),(18,22),(33,37),(32,40),(34,42),(28,30),(36,52),(6,22),(5,37),(7,39),(33,40),(7,22),(8,40),(22,26),(14,22),(26,30),(14,30),(0,41),(2,40)]
noncomputable def p37_K : List CutV := p37_C.map (mkCut p37_Z)
theorem p37_W : ∀ c ∈ p37_K, CutP p37_R p37_T c := cutsGood p37_Y (by decide +kernel)
theorem p37_Q : p37_P.all (sepOK p37_T) = true := by decide +kernel
def p37_D4 : List StD := []
theorem p37_I4 : LevelN p37_R p37_T 4 p37_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p37_D5 : List StD := [
([w34,w1,w2,w0,w3,w5],dL 0x0,dS 0x12110c100f070e020d0b0a0905060301,dH 0x6b6aff7271ff746f6aff6867ff6867ff736f67ff72716dff706d6aff6f6e6dff6867ff6cff6b6a65ff6965ff686765ff6665),
([w35,w1,w4,w2,w3,w5],dL 0x0,dS 0x11615100f040c0b0a0506080e0207,dH 0x6c6bff6a69ff6a69ff737270ff6c6bff6a69ff717066ff6f6b66ff6a69ff6e66ff6dff6c6b65ff6a6965ff6865ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p37_C5x0 : levelOK p37_T p37_K p37_P 4 (p37_D4.map Prod.fst) ((p37_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p37_I5 : LevelN p37_R p37_T 5 p37_D5 := levelStep p37_B p37_W p37_Q p37_I4 (chunks 64 p37_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p37_C5x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p37_D6 : List StD := [
([w1,w4,w2,w0,w3,w5],dL 0x6005004003002001,dS 0x1014130d0c0b0a090807060504030201,dH 0x6f6e04ff74706b06ff736e04ff6a6903ff6a0403ff726903ff71706505ff6f6e04ff6d6c6b65ff6a6903ff0201ff0201ff0201ff69660201ff68676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p37_C6x0 : levelOK p37_T p37_K p37_P 5 (p37_D5.map Prod.fst) ((p37_D6.drop (0*64)).take 64) = true := by decide +kernel
theorem p37_I6 : LevelN p37_R p37_T 6 p37_D6 := levelStep p37_B p37_W p37_Q p37_I5 (chunks 64 p37_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p37_C6x0
  ))
theorem p37_L : LowN p37_R p37_T 7 := lowSearch p37_B p37_I6 (by decide +kernel)
def p45_T : Nat := 0xfce0fce0fce0fce0fce0fce0fce0fce0
def p45_R : List Nat := [0, 1, 2, 3]
def p45_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
theorem p45_B : baseOK p45_T p45_R p45_E = true := by decide +kernel
theorem p45_S0 : SliceN p45_R p45_T (0x55555555555555555555555555555555,4,[1, 2, 3]) := mkSlice (w:=0) p45_B p5_B p5_L (by decide +kernel)
def p45_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1, 2, 3])]
theorem p45_Y : ∀ s ∈ p45_Z, SliceN p45_R p45_T s := by
  unfold p45_Z
  simp only [List.forall_mem_cons]
  exact ⟨p45_S0,by simp⟩
noncomputable def p45_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p45_P : List (Nat × Nat) := [(4,6),(4,5),(9,11)]
noncomputable def p45_K : List CutV := p45_C.map (mkCut p45_Z)
theorem p45_W : ∀ c ∈ p45_K, CutP p45_R p45_T c := cutsGood p45_Y (by decide +kernel)
theorem p45_Q : p45_P.all (sepOK p45_T) = true := by decide +kernel
def p45_D3 : List StD := []
theorem p45_I3 : LevelN p45_R p45_T 3 p45_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p45_D4 : List StD := [
([w1,w4,w2,w0],dL 0x1,dS 0x30201,dH 0x1ff01ff01ff01ff01ff67666501)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p45_C4x0 : levelOK p45_T p45_K p45_P 3 (p45_D3.map Prod.fst) ((p45_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p45_I4 : LevelN p45_R p45_T 4 p45_D4 := levelStep p45_B p45_W p45_Q p45_I3 (chunks 64 p45_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p45_C4x0
  ))
theorem p45_L : LowN p45_R p45_T 5 := lowSearch p45_B p45_I4 (by decide +kernel)
def p46_T : Nat := 0xfee0fee0fee0fee0fee0fee0fee0fee0
def p46_R : List Nat := [0, 1, 2, 3]
def p46_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem p46_B : baseOK p46_T p46_R p46_E = true := by decide +kernel
theorem p46_S0 : SliceN p46_R p46_T (0x55555555555555555555555555555555,4,[1, 2, 3]) := mkSlice (w:=0) p46_B p5_B p5_L (by decide +kernel)
def p46_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1, 2, 3])]
theorem p46_Y : ∀ s ∈ p46_Z, SliceN p46_R p46_T s := by
  unfold p46_Z
  simp only [List.forall_mem_cons]
  exact ⟨p46_S0,by simp⟩
noncomputable def p46_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p46_P : List (Nat × Nat) := [(4,6),(4,5)]
noncomputable def p46_K : List CutV := p46_C.map (mkCut p46_Z)
theorem p46_W : ∀ c ∈ p46_K, CutP p46_R p46_T c := cutsGood p46_Y (by decide +kernel)
theorem p46_Q : p46_P.all (sepOK p46_T) = true := by decide +kernel
def p46_D3 : List StD := []
theorem p46_I3 : LevelN p46_R p46_T 3 p46_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p46_D4 : List StD := [
([w1,w4,w2,w0],dL 0x1,dS 0x201,dH 0x1ff01ff01ff01ff01ff666501)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p46_C4x0 : levelOK p46_T p46_K p46_P 3 (p46_D3.map Prod.fst) ((p46_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p46_I4 : LevelN p46_R p46_T 4 p46_D4 := levelStep p46_B p46_W p46_Q p46_I3 (chunks 64 p46_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p46_C4x0
  ))
theorem p46_L : LowN p46_R p46_T 5 := lowSearch p46_B p46_I4 (by decide +kernel)
def p44_T : Nat := 0xfff8fa00fff8fa00fff8fa00fff8fa00
def p44_R : List Nat := [0, 1, 2, 3, 4]
def p44_E : List (Nat × Nat × Nat) := [(0,8,9),(1,17,19),(2,8,12),(3,1,9),(4,3,19)]
theorem p44_B : baseOK p44_T p44_R p44_E = true := by decide +kernel
theorem p44_S0 : SliceN p44_R p44_T (0x33333333333333333333333333333333,5,[0, 2, 3, 4]) := mkSlice (w:=0) p44_B p45_B p45_L (by decide +kernel)
theorem p44_S1 : SliceN p44_R p44_T (0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4]) := mkSlice (w:=2) p44_B p46_B p46_L (by decide +kernel)
theorem p44_S2 : SliceN p44_R p44_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0, 1, 3, 4]) := mkSlice (w:=0) p44_B p15_B p15_L (by decide +kernel)
theorem p44_S3 : SliceN p44_R p44_T (0x11111111111111111111111111111111,4,[2, 3, 4]) := mkSlice (w:=0) p44_B p5_B p5_L (by decide +kernel)
def p44_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0, 2, 3, 4]),(0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0, 1, 3, 4]),(0x11111111111111111111111111111111,4,[2, 3, 4])]
theorem p44_Y : ∀ s ∈ p44_Z, SliceN p44_R p44_T s := by
  unfold p44_Z
  simp only [List.forall_mem_cons]
  exact ⟨p44_S0,p44_S1,p44_S2,p44_S3,by simp⟩
noncomputable def p44_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2,dC 0x3,dC 0x4,dC 0x3020104,dC 0x4030102,dC 0x4030103,dC 0x3020204,dC 0x4030202,dC 0x4030203,dC 0x4030302,dC 0x4030301,dC 0x4030401,dC 0x4030402]
def p44_P : List (Nat × Nat) := [(17,19),(17,21),(8,12),(8,9),(18,19),(10,12),(3,9),(1,9),(4,20),(1,19),(9,17),(16,24),(8,24),(18,24),(8,26),(0,24)]
noncomputable def p44_K : List CutV := p44_C.map (mkCut p44_Z)
theorem p44_W : ∀ c ∈ p44_K, CutP p44_R p44_T c := cutsGood p44_Y (by decide +kernel)
theorem p44_Q : p44_P.all (sepOK p44_T) = true := by decide +kernel
def p44_D3 : List StD := []
theorem p44_I3 : LevelN p44_R p44_T 3 p44_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p44_D4 : List StD := [
([w4,w2,w0,w36,w3],dL 0x0,dS 0xb030a0905040807020601,dH 0x6b6aff6f6c69ff6b6aff6e67ff6e6a67ff6e67ff6d6c65ff6b6a65ff696865ff676665),
([w1,w4,w0,w37,w3],dL 0x0,dS 0xb0a090608070103020504,dH 0x6867ff6f6d6bff6867ff6e6d69ff6c6967ff6b6a69ff6665ff686765ff6665ff6665),
([w38,w4,w2,w0,w3],dL 0x0,dS 0xc0a0d0807060203040501,dH 0x6f6d6cff6968ff6968ff6e6d65ff6c6b65ff6a6865ff6766ff6766ff696866ff676665),
([w39,w1,w4,w0,w3],dL 0x0,dS 0xd0f090c0e050406010203,dH 0x6f6d6cff6e6d67ff6c6b67ff6a69ff6a69ff6a6967ff6665ff6665ff686765ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p44_C4x0 : levelOK p44_T p44_K p44_P 3 (p44_D3.map Prod.fst) ((p44_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p44_I4 : LevelN p44_R p44_T 4 p44_D4 := levelStep p44_B p44_W p44_Q p44_I3 (chunks 64 p44_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p44_C4x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p44_D5 : List StD := [
([w1,w4,w2,w11,w0,w3],dL 0x7006005,dS 0x8090b0d0c010603020504,dH 0x6f6e6dff6cff6bff686703ff686703ff6703ff0201ff0201ff0201ff6a6901ff666501ff666501ff6501ff686765ff6665),
([w1,w4,w2,w0,w3,w14],dL 0xa009008,dS 0x9080d0c0b0f0e010603020504,dH 0x71ff70ff6f6e6dff6703ff6867ff6867ff6a0201ff6c6a01ff6b6a01ff6a6901ff6501ff6665ff6665ff686765ff6665),
([w40,w1,w4,w2,w0,w3],dL 0xc00b,dS 0x100c090d080302010405,dH 0x6e6d6cff6968ff6968ff0201ff0201ff0201ff6665ff6665ff696865ff0201ff6bff6aff6968ff670201ff6665),
([w41,w1,w4,w2,w0,w3],dL 0xe00d,dS 0x100d08090c0203010504,dH 0x6e6d6cff6968ff6968ff0201ff0201ff0201ff6665ff6665ff696865ff0201ff6bff6aff6968ff670201ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p44_C5x0 : levelOK p44_T p44_K p44_P 4 (p44_D4.map Prod.fst) ((p44_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p44_I5 : LevelN p44_R p44_T 5 p44_D5 := levelStep p44_B p44_W p44_Q p44_I4 (chunks 64 p44_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p44_C5x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p44_D6 : List StD := [
([w1,w4,w2,w0,w3],dL 0x4003002001,dS 0xc0d08090504030201,dH 0x6d6c6b6aff676603ff676603ff0201ff0201ff0201ff696804ff696804ff676603ff650201)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p44_C6x0 : levelOK p44_T p44_K p44_P 5 (p44_D5.map Prod.fst) ((p44_D6.drop (0*64)).take 64) = true := by decide +kernel
theorem p44_I6 : LevelN p44_R p44_T 6 p44_D6 := levelStep p44_B p44_W p44_Q p44_I5 (chunks 64 p44_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p44_C6x0
  ))
theorem p44_L : LowN p44_R p44_T 7 := lowSearch p44_B p44_I6 (by decide +kernel)
def p43_T : Nat := 0xffffffa0ffee0000ffffffa0ffee0000
def p43_R : List Nat := [0, 1, 2, 3, 4, 5]
def p43_E : List (Nat × Nat × Nat) := [(0,16,17),(1,16,18),(2,33,37),(3,16,24),(4,1,17),(5,5,37)]
theorem p43_B : baseOK p43_T p43_R p43_E = true := by decide +kernel
theorem p43_S0 : SliceN p43_R p43_T (0x33333333333333333333333333333333,7,[0, 2, 3, 4, 5]) := mkSlice (w:=0) p43_B p44_B p44_L (by decide +kernel)
def p43_Z : List SliceD := [(0x33333333333333333333333333333333,7,[0, 2, 3, 4, 5])]
theorem p43_Y : ∀ s ∈ p43_Z, SliceN p43_R p43_T s := by
  unfold p43_Z
  simp only [List.forall_mem_cons]
  exact ⟨p43_S0,by simp⟩
noncomputable def p43_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p43_P : List (Nat × Nat) := []
noncomputable def p43_K : List CutV := p43_C.map (mkCut p43_Z)
theorem p43_W : ∀ c ∈ p43_K, CutP p43_R p43_T c := cutsGood p43_Y (by decide +kernel)
theorem p43_Q : p43_P.all (sepOK p43_T) = true := by decide +kernel
def p43_D6 : List StD := []
theorem p43_I6 : LevelN p43_R p43_T 6 p43_D6 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p43_D7 : List StD := [
([w1,w4,w2,w0,w3,w5],dL 0x1,dS 0x0,dH 0x1ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p43_C7x0 : levelOK p43_T p43_K p43_P 6 (p43_D6.map Prod.fst) ((p43_D7.drop (0*64)).take 64) = true := by decide +kernel
theorem p43_I7 : LevelN p43_R p43_T 7 p43_D7 := levelStep p43_B p43_W p43_Q p43_I6 (chunks 64 p43_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p43_C7x0
  ))
theorem p43_L : LowN p43_R p43_T 8 := lowSearch p43_B p43_I7 (by decide +kernel)
def ptopT : Nat := 0xfffffff0ffffa0a0ffc0eec000000000
def ptopR : List Nat := [0, 1, 2, 3, 4, 5, 6]
def ptopE : List (Nat × Nat × Nat) := [(0,40,41),(1,36,38),(2,34,38),(3,33,41),(4,40,56),(5,6,38),(6,5,69)]
theorem ptopB : baseOK ptopT ptopR ptopE = true := by decide +kernel
theorem ptopS0 : SliceN ptopR ptopT (0x55555555555555555555555555555555,8,[1, 2, 3, 4, 5, 6]) := mkSlice (w:=0) ptopB p2_B p2_L (by decide +kernel)
theorem ptopS1 : SliceN ptopR ptopT (0xffff0000ffff0000ffff0000ffff,8,[0, 1, 2, 3, 5, 6]) := mkSlice (w:=0) ptopB p8_B p8_L (by decide +kernel)
theorem ptopS2 : SliceN ptopR ptopT (0x33333333333333333333333333333333,8,[0, 2, 3, 4, 5, 6]) := mkSlice (w:=0) ptopB p23_B p23_L (by decide +kernel)
theorem ptopS3 : SliceN ptopR ptopT (0xffffffff00000000ffffffff00000000,8,[0, 1, 2, 3, 4, 6]) := mkSlice (w:=32) ptopB p24_B p24_L (by decide +kernel)
theorem ptopS4 : SliceN ptopR ptopT (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,7,[0, 1, 3, 4, 5, 6]) := mkSlice (w:=0) ptopB p32_B p32_L (by decide +kernel)
theorem ptopS5 : SliceN ptopR ptopT (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[0, 1, 3, 4, 5, 6]) := mkSlice (w:=4) ptopB p34_B p34_L (by decide +kernel)
theorem ptopS6 : SliceN ptopR ptopT (0xcccccccccccccccccccccccccccccccc,6,[0, 2, 3, 4, 5, 6]) := mkSlice (w:=2) ptopB p36_B p36_L (by decide +kernel)
theorem ptopS7 : SliceN ptopR ptopT (0xff00ff00ff00ff00ff00ff00ff00ff,7,[0, 1, 2, 4, 5, 6]) := mkSlice (w:=0) ptopB p37_B p37_L (by decide +kernel)
theorem ptopS8 : SliceN ptopR ptopT (0xff00ff00ff00ff00ff00ff00ff00ff00,8,[0, 1, 2, 4, 5, 6]) := mkSlice (w:=8) ptopB p43_B p43_L (by decide +kernel)
def ptopZ : List SliceD := [(0x55555555555555555555555555555555,8,[1, 2, 3, 4, 5, 6]),(0xffff0000ffff0000ffff0000ffff,8,[0, 1, 2, 3, 5, 6]),(0x33333333333333333333333333333333,8,[0, 2, 3, 4, 5, 6]),(0xffffffff00000000ffffffff00000000,8,[0, 1, 2, 3, 4, 6]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,7,[0, 1, 3, 4, 5, 6]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[0, 1, 3, 4, 5, 6]),(0xcccccccccccccccccccccccccccccccc,6,[0, 2, 3, 4, 5, 6]),(0xff00ff00ff00ff00ff00ff00ff00ff,7,[0, 1, 2, 4, 5, 6]),(0xff00ff00ff00ff00ff00ff00ff00ff00,8,[0, 1, 2, 4, 5, 6])]
theorem ptopY : ∀ s ∈ ptopZ, SliceN ptopR ptopT s := by
  unfold ptopZ
  simp only [List.forall_mem_cons]
  exact ⟨ptopS0,ptopS1,ptopS2,ptopS3,ptopS4,ptopS5,ptopS6,ptopS7,ptopS8,by simp⟩
noncomputable def ptopC : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2,dC 0x3,dC 0x4,dC 0x6010201,dC 0x6020202,dC 0x6020205,dC 0x6020206,dC 0x7030106020202,dC 0x7020106010201,dC 0x7,dC 0x7030106020204,dC 0x7030106020208,dC 0x6020103,dC 0x7030406020202,dC 0x7030406020204,dC 0x6020403,dC 0x6020208,dC 0x6020204,dC 0x6020209,dC 0x5,dC 0x6,dC 0x8,dC 0x9]
def ptopP : List (Nat × Nat) := [(70,71),(40,41),(65,80),(36,38),(40,42),(38,52),(4,38),(34,38),(73,77),(38,50),(34,54),(34,42),(33,41),(40,56),(65,81),(6,38),(7,39),(18,80),(7,69),(9,41),(15,77),(96,104),(68,100),(50,54),(33,39),(40,46)]
noncomputable def ptopK : List CutV := ptopC.map (mkCut ptopZ)
theorem ptopW : ∀ c ∈ ptopK, CutP ptopR ptopT c := cutsGood ptopY (by decide +kernel)
theorem ptopQ : ptopP.all (sepOK ptopT) = true := by decide +kernel
def ptopD6 : List StD := []
theorem ptopI6 : LevelN ptopR ptopT 6 ptopD6 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def ptopD7 : List StD := [
([w1,w42,w0,w3,w5,w9,w10],dL 0xe00d00c00b00700a009,dS 0x17161514040a05131211100f0e0d0c01090208,dH 0x7ff740504ff776d05ff6b0401ff6c6b01ff6c0501ff716a0604ff76756f69ff746d05ff6c6b01ff730403ff676503ff676503ff720301ff69676503ff71686602ff706f6866ff6e6d6866ff6c6b6601ff6a696866ff68676665),
([w43,w1,w0,w3,w5,w9,w10],dL 0x1101000f00b008,dS 0x171a1615141904131211100f0e020d0c0518090801,dH 0x5ff750402ff796f04ff6d0302ff6e6d03ff6e0403ff787302ff7776716aff756f04ff6e6d03ff747302ff72716c65ff706f6c65ff6e6d6503ff6c6b6a65ff690201ff676601ff676601ff686601ff676601ff67666501)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ptopC7x0 : levelOK ptopT ptopK ptopP 6 (ptopD6.map Prod.fst) ((ptopD7.drop (0*64)).take 64) = true := by decide +kernel
theorem ptopI7 : LevelN ptopR ptopT 7 ptopD7 := levelStep ptopB ptopW ptopQ ptopI6 (chunks 64 ptopD7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact ptopC7x0
  ))
set_option maxHeartbeats 0 in
noncomputable def ptopD8 : List StD := [
([w1,w2,w0,w3,w5,w9,w10],dL 0x3014013012008007006005,dS 0x170d160c14100f0e04050b0a0908030201,dH 0x8ff717006ff757006ff6f6e02ff6f6e02ff6f0602ff747207ff73720705ff71700605ff6f6e02ff6d6c680403ff69680403ff69680403ff6b6a040302ff69680403ff666501ff666501ff666501ff670201ff666501ff666501)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ptopC8x0 : levelOK ptopT ptopK ptopP 7 (ptopD7.map Prod.fst) ((ptopD8.drop (0*64)).take 64) = true := by decide +kernel
theorem ptopI8 : LevelN ptopR ptopT 8 ptopD8 := levelStep ptopB ptopW ptopQ ptopI7 (chunks 64 ptopD8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact ptopC8x0
  ))
set_option maxHeartbeats 0 in
noncomputable def ptopD9 : List StD := [
([w1,w4,w2,w0,w3,w5,w9],dL 0x18017016015004003002001,dS 0x17160c14100f0e1809081207060504030201,dH 0x767204ff717002ff710402ff75740807ff737204ff717002ff6e6d0605ff6e060504ff6f060502ff6e6d0605ff6c6803ff6b680403ff6a0302ff696803ff696803ff666501ff666501ff670201ff666501ff666501ff666501)]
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

end PEqualNP.Outside.V_meta_108356__k10_aux

theorem PEqualNP.Outside.V_meta_108356__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732515575372135232019797901312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732515575372135232019797901312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_108356__k10_aux.upper, PEqualNP.Outside.V_meta_108356__k10_aux.lower⟩
