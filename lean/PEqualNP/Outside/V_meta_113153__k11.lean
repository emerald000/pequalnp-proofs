import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113153__k11_aux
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

def target (x : Fin 7 → Bool) : Bool := (340282366919372340222607839490664859776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def wit : Circuit := ⟨[⟨GateOp.and, [0, 1]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [11, 8]⟩, ⟨GateOp.and, [9, 12]⟩, ⟨GateOp.or, [13, 5]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.or, [15, 6]⟩, ⟨GateOp.and, [14, 16]⟩], 17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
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
def w0 : Nat := dw 0xffff0000ffff0000
def w1 : Nat := dw 0xff00ff00ff00ff00
def w2 : Nat := dw 0xf0f0f0f0f0f0f0f0
def w3 : Nat := dw 0xaaaaaaaaaaaaaaaa
def w4 : Nat := dw 0xcccccccccccccccc
def w5 : Nat := dw 0xffffffff00000000
def w6 : Nat := 0xffffffffffffffff0000000000000000
def w7 : Nat := dw 0xf0f00000f0f00000
def w8 : Nat := dw 0xff000000ff000000
def w9 : Nat := dw 0xffff0000
def w10 : Nat := 0xffff0000ffff0000
def w11 : Nat := 0xffffffffffffffffff000000ff000000
def w12 : Nat := dw 0xfffffffff0f00000
def w13 : Nat := dw 0xfff0fff0fff0fff0
def w14 : Nat := dw 0x8888888888888888
def w15 : Nat := dw 0xaa00aa00aa00aa00
def w16 : Nat := dw 0xc0c0c0c0c0c0c0c0
def w17 : Nat := dw 0x3333000033330000
def w18 : Nat := dw 0x5555000055550000
def w19 : Nat := dw 0xfafafafafafafafa
def w20 : Nat := dw 0xffccffccffccffcc
def w21 : Nat := 0xffffffffffffffffff00ff00ff00ff00
def w22 : Nat := dw 0xfffffffff0f0f0f0
def w23 : Nat := dw 0xf000f000f000f00
def w24 : Nat := dw 0xaaaa0000aaaa0000
def w25 : Nat := dw 0xcccc0000cccc0000
def w26 : Nat := dw 0xffff8888ffff8888
def w27 : Nat := dw 0xffffffffaaaaaaaa
def w28 : Nat := 0xffffffffffffffffcccccccccccccccc
def w29 : Nat := dw 0x5500550055005500
def w30 : Nat := dw 0x3030303030303030
def w31 : Nat := dw 0xffffaaaaffffaaaa
def w32 : Nat := dw 0xff000000ff0000
def w33 : Nat := dw 0xffffccccffffcccc
def w34 : Nat := dw 0xf0f00000f0f0000
def w35 : Nat := dw 0xf000f000f000f0
def w36 : Nat := dw 0x2222222222222222
def w37 : Nat := dw 0x4444444444444444
def w38 : Nat := 0xffff0000ffff0000ff000000ff000000
def w39 : Nat := dw 0xffff0000f0f00000
def w40 : Nat := dw 0xfaf0faf0faf0faf0
def w41 : Nat := dw 0xffc0ffc0ffc0ffc0
def w42 : Nat := dw 0xaaa0aaa0aaa0aaa0
def w43 : Nat := dw 0xccc0ccc0ccc0ccc0
def w44 : Nat := 0xf0f0f0f0f0f0f0f0
def w45 : Nat := dw 0xff00ff00
def w46 : Nat := dw 0xa0a0a0a0a0a0a0a0
def w47 : Nat := dw 0xcc00cc00cc00cc00
def w48 : Nat := dw 0xcccc8888cccc8888
def w49 : Nat := dw 0xaaaa8888aaaa8888
def w50 : Nat := dw 0xaaaa0000aaaa
def w51 : Nat := dw 0xa0a0a0a0a0a0a0a
def w52 : Nat := 0xffffffff00000000fffffffff0f0f0f0
def w53 : Nat := dw 0xaa00aa00aa00aa
def w54 : Nat := dw 0xaaaaaaaa
def w55 : Nat := 0xffffffffffffffff00000000ff00ff00
def w56 : Nat := dw 0xc0c0c0c0c0c0c0c
def w57 : Nat := dw 0xcccc0000cccc
def w58 : Nat := dw 0xcc00cc00cc00cc
def w59 : Nat := 0xcccccccccccccccc
def w60 : Nat := 0xff00ff00ff00ff00
def w61 : Nat := dw 0xf0f0f0f0
def w62 : Nat := dw 0xf000f000f000f000
def w63 : Nat := dw 0xfafafafa
def w64 : Nat := 0xffccffccffccffcc
def w65 : Nat := dw 0x5050505050505050
def w66 : Nat := dw 0x3300330033003300
def w67 : Nat := dw 0x7777000077770000
def w68 : Nat := dw 0x50f050f050f050f0
def w69 : Nat := dw 0x3f003f003f003f00
def w70 : Nat := dw 0xa0aaaaa0a0aaaaa
def w71 : Nat := dw 0xcccccc00cccccc
def w72 : Nat := dw 0xfafaaaaafafaaaaa
def w73 : Nat := dw 0xffccccccffcccccc
def w74 : Nat := dw 0xaaaa0a0aaaaa
def w75 : Nat := 0xcccc0000cccc00cccccc00cccccc
def w76 : Nat := dw 0xc8c8c8c8c8c8c8c8
def w77 : Nat := dw 0xfafa0000fafa0000
def w78 : Nat := dw 0xf0f0a0a0f0f0a0a0
def w79 : Nat := dw 0xff550000ff550000
def w80 : Nat := dw 0x88cc88cc88cc88cc
def w81 : Nat := dw 0xf0f0a0a0f0f0a0a
def w82 : Nat := dw 0xffff0000aaaa0000
def w83 : Nat := 0xffffffff00000000ffffffffaaaaaaaa
def w84 : Nat := dw 0xff00cc00ff00cc00
def w85 : Nat := dw 0xf3f30000f3f30000
def w86 : Nat := dw 0x8a8a8a8a8a8a8a8a
def w87 : Nat := dw 0xaa88aa88aa88aa88
def w88 : Nat := dw 0xffcc0000ffcc0000
def w89 : Nat := dw 0xff00cc00ff00cc
def w90 : Nat := 0xffffffffffffffff00000000cccccccc
def w91 : Nat := 0xffff0000ffff0000cccc0000cccc0000
def w92 : Nat := 0xfffffffff0f00000
def w93 : Nat := dw 0xc0c0ccccc0c0cccc
def w94 : Nat := 0xfffffffff0f0f0f0
def w95 : Nat := 0xffffffff00000000ff000000
def w96 : Nat := dw 0xaa00aaaaaa00aaaa
def w97 : Nat := 0xffffffff00000000ff00ff00
def w98 : Nat := 0xffffffffffffffffaaaaaaaaaaaaaaaa
def w99 : Nat := 0xaaaaaaaaaaaaaaaa
def w100 : Nat := dw 0xffffffffcccccccc
def w101 : Nat := dw 0xcccccccc
def w102 : Nat := dw 0xfff00000fff00000
def w103 : Nat := dw 0xff000000ff00
def w104 : Nat := dw 0xfffff0f0fffff0f0
def w105 : Nat := dw 0xf0f00000f0f0
def w106 : Nat := dw 0xffffff00ffffff00
def w107 : Nat := dw 0xffffffffffff0000
def w108 : Nat := 0xffffffffffffffffffff0000ffff0000
def w109 : Nat := dw 0xffff00000000
def w110 : Nat := dw 0xfaf0aaa0faf0aaa0
def w111 : Nat := dw 0xffc0ccc0ffc0ccc0
def w112 : Nat := dw 0xffff0000a0a00000
def w113 : Nat := dw 0xfac8fac8fac8fac8
def w114 : Nat := 0xfafafafafafafafac8c8c8c8c8c8c8c8
def w115 : Nat := 0xffffffff00000000fffffffffafafafa
def w116 : Nat := 0xfafafafafafafafafa00fa00fa00fa00
def w117 : Nat := dw 0xfaf0aa00faf0aa00
def w118 : Nat := 0xffffffff0000000055005500
def w119 : Nat := 0xffffaaaaffffaaaaff00aa00ff00aa00
def w120 : Nat := 0xffffffff0000000055550000
def w121 : Nat := dw 0xffccffccaa88aa88
def w122 : Nat := dw 0xf0fffff0a0aaaaa
def w123 : Nat := dw 0xffc0c0c0ffc0c0c0
def w124 : Nat := 0xffffffff30303030
def w125 : Nat := 0xffff0000ffff0000cc000000cc000000
def w126 : Nat := dw 0xffccffccf0c0f0c0
def w127 : Nat := 0xffffffffffffffff00000000ffccffcc
def w128 : Nat := dw 0xffffccccf0f0c0c0
def w129 : Nat := 0xffffffff33330000
def w130 : Nat := 0xffffff00ffffff00cccccc00cccccc
def w131 : Nat := 0xffffffff00f000f0
def w132 : Nat := 0xffffffff000000000f000f00
def w133 : Nat := dw 0xff00ff00f0000000
def w134 : Nat := 0xfffffffff0f000000000000000000000
def w135 : Nat := 0xfffff0f0fffff0f0ff00f000ff00f000
def w136 : Nat := 0xffffffff000000000f0f0000
def w137 : Nat := dw 0xffffff00f0f0f000
def w138 : Nat := dw 0xffffaaaafafaaaaa
def w139 : Nat := 0xf0f0f0f0f0f0f0f0f0000000f0000000
def w140 : Nat := 0xffffffff00000000ff00000000000000
def w141 : Nat := 0xffffffff00ff0000
def w142 : Nat := 0xffffccccffffccccffccccccffcccccc
def w143 : Nat := dw 0xffffffff88888888
def w144 : Nat := 0xffffffffffffffff8888888888888888
def w145 : Nat := dw 0xeeee0000eeee0000
def w146 : Nat := dw 0xeeeeeeee
def w147 : Nat := 0xeeeeeeeeeeeeeeee
def w148 : Nat := dw 0xdddd0000dddd0000
def w149 : Nat := dw 0xffffffff22222222
def w150 : Nat := 0xffffffffffffffff2222222222222222
def w151 : Nat := dw 0xbbbb0000bbbb0000
def w152 : Nat := dw 0xffffffff44444444
def w153 : Nat := 0xffffffffffffffff4444444444444444
def w154 : Nat := dw 0x5f5f00005f5f0000
def w155 : Nat := dw 0xffffffffa0a0a0a0
def w156 : Nat := 0xffffffffffffffffa0a0a0a0a0a0a0a0
def w157 : Nat := dw 0x3232323232323232
def w158 : Nat := 0xfafafafafafafafa
def w159 : Nat := dw 0xf5f50000f5f50000
def w160 : Nat := dw 0xffffffff0a0a0a0a
def w161 : Nat := 0xffffffffffffffff0a0a0a0a0a0a0a0a
def w162 : Nat := dw 0xafaf0000afaf0000
def w163 : Nat := dw 0xffffffff50505050
def w164 : Nat := 0xffffffffffffffff5050505050505050
def w165 : Nat := dw 0x55ff000055ff0000
def w166 : Nat := dw 0xffffffffaa00aa00
def w167 : Nat := 0xffffffffffffffffaa00aa00aa00aa00
def w168 : Nat := dw 0xffaa0000ffaa0000
def w169 : Nat := dw 0xffaaffaa
def w170 : Nat := 0xffaaffaaffaaffaa
def w171 : Nat := dw 0xffffffff00aa00aa
def w172 : Nat := 0xffffffffffffffff00aa00aa00aa00aa
def w173 : Nat := dw 0xddccddccddccddcc
def w174 : Nat := dw 0xaaff0000aaff0000
def w175 : Nat := dw 0xffffffff55005500
def w176 : Nat := 0xffffffffffffffff5500550055005500
def w177 : Nat := dw 0xffffffffaaaa0000
def w178 : Nat := 0xffffffffffffffffaaaa0000aaaa0000
def w179 : Nat := dw 0x3333222233332222
def w180 : Nat := dw 0xff00aa00ff00aa00
def w181 : Nat := dw 0xff00aa00ff00aa
def w182 : Nat := dw 0xffffaaaa
def w183 : Nat := 0xffffaaaaffffaaaa
def w184 : Nat := dw 0xffffffff0000aaaa
def w185 : Nat := 0xffffffffffffffff0000aaaa0000aaaa
def w186 : Nat := dw 0xffffffff55550000
def w187 : Nat := 0xffffffffffffffff5555000055550000
def w188 : Nat := dw 0xffff000055550000
def w189 : Nat := 0xffff0000ffff0000aaaa0000aaaa0000
def w190 : Nat := 0xffff0000ffff00005555000055550000
def w191 : Nat := dw 0x3f3f00003f3f0000
def w192 : Nat := dw 0xffffffffc0c0c0c0
def w193 : Nat := 0xffffffffffffffffc0c0c0c0c0c0c0c0
def w194 : Nat := dw 0xfcfc0000fcfc0000
def w195 : Nat := dw 0xfcfcfcfc
def w196 : Nat := 0xfcfcfcfcfcfcfcfc
def w197 : Nat := dw 0xffffffff0c0c0c0c
def w198 : Nat := 0xffffffffffffffff0c0c0c0c0c0c0c0c
def w199 : Nat := dw 0xbabababababababa
def w200 : Nat := dw 0xcfcf0000cfcf0000
def w201 : Nat := dw 0xffffffff30303030
def w202 : Nat := 0xffffffffffffffff3030303030303030
def w203 : Nat := dw 0x33ff000033ff0000
def w204 : Nat := dw 0xffffffffcc00cc00
def w205 : Nat := 0xffffffffffffffffcc00cc00cc00cc00
def w206 : Nat := dw 0x5544554455445544
def w207 : Nat := dw 0xffccffcc
def w208 : Nat := dw 0xff330000ff330000
def w209 : Nat := dw 0xffffffff00cc00cc
def w210 : Nat := 0xffffffffffffffff00cc00cc00cc00cc
def w211 : Nat := dw 0xccff0000ccff0000
def w212 : Nat := dw 0xffffffff33003300
def w213 : Nat := 0xffffffffffffffff3300330033003300
def w214 : Nat := dw 0xffffffffcccc0000
def w215 : Nat := 0xffffffffffffffffcccc0000cccc0000
def w216 : Nat := dw 0x5555444455554444
def w217 : Nat := dw 0xf0f0c0c0f0f0c0c0
def w218 : Nat := dw 0xf0f0c0c0f0f0c0c
def w219 : Nat := dw 0xffffcccc
def w220 : Nat := 0xffffccccffffcccc
def w221 : Nat := dw 0xffffffff0000cccc
def w222 : Nat := 0xffffffffffffffff0000cccc0000cccc
def w223 : Nat := dw 0xffffffff33330000
def w224 : Nat := 0xffffffffffffffff3333000033330000
def w225 : Nat := dw 0xffff0000cccc0000
def w226 : Nat := dw 0xffff000033330000
def w227 : Nat := 0xffff0000ffff00003333000033330000
def w228 : Nat := dw 0xfff00000fff0000
def w229 : Nat := dw 0xfffffffff000f000
def w230 : Nat := 0xfffffffffffffffff000f000f000f000
def w231 : Nat := dw 0x5550555055505550
def w232 : Nat := dw 0x3330333033303330
def w233 : Nat := dw 0xfff00000fff0
def w234 : Nat := dw 0xfff0fff0
def w235 : Nat := 0xfff0fff0fff0fff0
def w236 : Nat := dw 0xff0f0000ff0f0000
def w237 : Nat := dw 0xffffffff00f000f0
def w238 : Nat := 0xffffffffffffffff00f000f000f000f0
def w239 : Nat := dw 0xf0ff0000f0ff0000
def w240 : Nat := dw 0xffffffff0f000f00
def w241 : Nat := 0xffffffffffffffff0f000f000f000f00
def w242 : Nat := 0xfffffffffffffffff0f00000f0f00000
def w243 : Nat := dw 0xfffff0f0
def w244 : Nat := 0xfffff0f0fffff0f0
def w245 : Nat := dw 0xff00fff0ff00fff0
def w246 : Nat := dw 0xff000f00ff000f00
def w247 : Nat := dw 0xffffffff0000f0f0
def w248 : Nat := 0xffffffffffffffff0000f0f00000f0f0
def w249 : Nat := dw 0xcfcfcccccfcfcccc
def w250 : Nat := dw 0xffffffff0f0f0000
def w251 : Nat := 0xffffffffffffffff0f0f00000f0f0000
def w252 : Nat := dw 0xffff00000f0f0000
def w253 : Nat := 0xffff0000ffff0000f0f00000f0f00000
def w254 : Nat := 0xffff0000ffff00000f0f00000f0f0000
def w255 : Nat := dw 0xffffffffff000000
def w256 : Nat := dw 0xffffff00
def w257 : Nat := 0xffffff00ffffff00
def w258 : Nat := dw 0xf0f0fff0f0f0fff0
def w259 : Nat := dw 0xf0f000f0f0f000f0
def w260 : Nat := dw 0xffffffff0000ff00
def w261 : Nat := 0xffffffffffffffff0000ff000000ff00
def w262 : Nat := dw 0xaaffaaaaaaffaaaa
def w263 : Nat := dw 0xffffffff00ff0000
def w264 : Nat := 0xffffffffffffffff00ff000000ff0000
def w265 : Nat := dw 0xffff0000ff000000
def w266 : Nat := dw 0xffff000000ff0000
def w267 : Nat := 0xffff0000ffff000000ff000000ff0000
def w268 : Nat := 0xffffffffffff0000
def w269 : Nat := 0xffffffff00000000ffff0000
def w270 : Nat := dw 0xeeeeeeeeeeeeeeee
def w271 : Nat := dw 0xffaaffaaffaaffaa
def w272 : Nat := dw 0xfcfcfcfcfcfcfcfc
def w273 : Nat := 0xfffffffffffffffff0f0f0f0f0f0f0f0
def w274 : Nat := dw 0xffffffffff00ff00
def w275 : Nat := 0xfffffffff0f00000ff000000f0000000
def p3_T : Nat := 0xffa0c080ffa0c080ffa0c080ffa0c080
def p3_R : List Nat := [0, 1, 2, 3, 4]
def p3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,5,21)]
theorem p3_B : baseOK p3_T p3_R p3_E = true := by decide +kernel
def p3_Z : List SliceD := []
theorem p3_Y : ∀ s ∈ p3_Z, SliceN p3_R p3_T s := by intro s h; cases h
noncomputable def p3_C : List (Nat × List (Nat × Nat × Nat)) := []
def p3_P : List (Nat × Nat) := [(12,14),(5,7),(10,14),(3,7),(6,7),(17,24),(6,14),(5,21),(4,21),(17,21),(10,24),(13,21)]
noncomputable def p3_K : List CutV := p3_C.map (mkCut p3_Z)
theorem p3_W : ∀ c ∈ p3_K, CutP p3_R p3_T c := cutsGood p3_Y (by decide +kernel)
theorem p3_Q : p3_P.all (sepOK p3_T) = true := by decide +kernel
def p3_D3 : List StD := []
theorem p3_I3 : LevelN p3_R p3_T 3 p3_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p3_D4 : List StD := [
([w3,w4,w2,w1,w0],dL 0x0,dS 0xc0b0a090807060504030201,dH 0x706c6bff6e67ff6867ff6f6c65ff6665ff6e67ff6d6c69ff6b6a69ff6867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p3_C4x0 : levelOK p3_T p3_K p3_P 3 (p3_D3.map Prod.fst) ((p3_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p3_I4 : LevelN p3_R p3_T 4 p3_D4 := levelStep p3_B p3_W p3_Q p3_I3 (chunks 64 p3_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p3_C4x0
  ))
theorem p3_L : LowN p3_R p3_T 5 := lowSearch p3_B p3_I4 (by decide +kernel)
def p4_T : Nat := 0xffa0e0a0ffa0e0a0ffa0e0a0ffa0e0a0
def p4_R : List Nat := [0, 1, 2, 3, 4]
def p4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,12,14),(2,1,5),(3,6,14),(4,8,24)]
theorem p4_B : baseOK p4_T p4_R p4_E = true := by decide +kernel
def p4_Z : List SliceD := []
theorem p4_Y : ∀ s ∈ p4_Z, SliceN p4_R p4_T s := by intro s h; cases h
noncomputable def p4_C : List (Nat × List (Nat × Nat × Nat)) := []
def p4_P : List (Nat × Nat) := [(4,5),(5,6),(4,7),(10,14),(0,5),(5,12),(4,13),(5,20),(4,21),(1,5),(16,24),(6,14),(12,14),(10,24),(8,24),(5,17)]
noncomputable def p4_K : List CutV := p4_C.map (mkCut p4_Z)
theorem p4_W : ∀ c ∈ p4_K, CutP p4_R p4_T c := cutsGood p4_Y (by decide +kernel)
theorem p4_Q : p4_P.all (sepOK p4_T) = true := by decide +kernel
def p4_D3 : List StD := []
theorem p4_I3 : LevelN p4_R p4_T 3 p4_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p4_D4 : List StD := [
([w3,w4,w2,w1,w0],dL 0x0,dS 0x100f0e0d0c0b0a090807060504030201,dH 0x706fff747368ff6e68ff737271ff706fff6e68ff6d6c65ff6b6a65ff696865ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p4_C4x0 : levelOK p4_T p4_K p4_P 3 (p4_D3.map Prod.fst) ((p4_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p4_I4 : LevelN p4_R p4_T 4 p4_D4 := levelStep p4_B p4_W p4_Q p4_I3 (chunks 64 p4_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p4_C4x0
  ))
theorem p4_L : LowN p4_R p4_T 5 := lowSearch p4_B p4_I4 (by decide +kernel)
def p6_T : Nat := 0xfc88fc88fc88fc88fc88fc88fc88fc88
def p6_R : List Nat := [0, 1, 2, 3]
def p6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,2,10)]
theorem p6_B : baseOK p6_T p6_R p6_E = true := by decide +kernel
def p6_Z : List SliceD := []
theorem p6_Y : ∀ s ∈ p6_Z, SliceN p6_R p6_T s := by intro s h; cases h
noncomputable def p6_C : List (Nat × List (Nat × Nat × Nat)) := []
def p6_P : List (Nat × Nat) := [(8,10),(1,3),(2,3),(3,6),(2,7),(5,12),(2,10),(3,5),(1,7),(6,10),(0,12)]
noncomputable def p6_K : List CutV := p6_C.map (mkCut p6_Z)
theorem p6_W : ∀ c ∈ p6_K, CutP p6_R p6_T c := cutsGood p6_Y (by decide +kernel)
theorem p6_Q : p6_P.all (sepOK p6_T) = true := by decide +kernel
def p6_D2 : List StD := []
theorem p6_I2 : LevelN p6_R p6_T 2 p6_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p6_D3 : List StD := [
([w3,w4,w2,w1],dL 0x0,dS 0xb0a090807060504030201,dH 0x6f6e6bff6665ff6d6c65ff6b6a67ff696867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p6_C3x0 : levelOK p6_T p6_K p6_P 2 (p6_D2.map Prod.fst) ((p6_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p6_I3 : LevelN p6_R p6_T 3 p6_D3 := levelStep p6_B p6_W p6_Q p6_I2 (chunks 64 p6_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p6_C3x0
  ))
theorem p6_L : LowN p6_R p6_T 4 := lowSearch p6_B p6_I3 (by decide +kernel)
def p5_T : Nat := 0xffccf8c8ffccf8c8ffccf8c8ffccf8c8
def p5_R : List Nat := [0, 1, 2, 3, 4]
def p5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,4,12),(4,2,18)]
theorem p5_B : baseOK p5_T p5_R p5_E = true := by decide +kernel
theorem p5_S0 : SliceN p5_R p5_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0, 1, 3, 4]) := mkSlice (w:=0) p5_B p6_B p6_L (by decide +kernel)
def p5_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0, 1, 3, 4])]
theorem p5_Y : ∀ s ∈ p5_Z, SliceN p5_R p5_T s := by
  unfold p5_Z
  simp only [List.forall_mem_cons]
  exact ⟨p5_S0,by simp⟩
noncomputable def p5_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p5_P : List (Nat × Nat) := [(4,6),(1,3),(2,3),(9,12),(2,6),(3,10),(2,11),(9,24),(2,18),(3,9),(1,11),(0,18),(6,10),(0,12)]
noncomputable def p5_K : List CutV := p5_C.map (mkCut p5_Z)
theorem p5_W : ∀ c ∈ p5_K, CutP p5_R p5_T c := cutsGood p5_Y (by decide +kernel)
theorem p5_Q : p5_P.all (sepOK p5_T) = true := by decide +kernel
def p5_D3 : List StD := []
theorem p5_I3 : LevelN p5_R p5_T 3 p5_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p5_D4 : List StD := [
([w3,w4,w2,w1,w0],dL 0x1,dS 0xe0d0c0b0a090807060504030201,dH 0x1ff6901ff727169ff706d65ff6f6e65ff6665ff6d6c67ff6b6a67ff696867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p5_C4x0 : levelOK p5_T p5_K p5_P 3 (p5_D3.map Prod.fst) ((p5_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p5_I4 : LevelN p5_R p5_T 4 p5_D4 := levelStep p5_B p5_W p5_Q p5_I3 (chunks 64 p5_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p5_C4x0
  ))
theorem p5_L : LowN p5_R p5_T 5 := lowSearch p5_B p5_I4 (by decide +kernel)
def p7_T : Nat := 0xf800c800f800c800f800c800f800c800
def p7_R : List Nat := [0, 1, 2, 3, 4]
def p7_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,10,14),(3,3,11),(4,12,28)]
theorem p7_B : baseOK p7_T p7_R p7_E = true := by decide +kernel
def p7_Z : List SliceD := []
theorem p7_Y : ∀ s ∈ p7_Z, SliceN p7_R p7_T s := by intro s h; cases h
noncomputable def p7_C : List (Nat × List (Nat × Nat × Nat)) := []
def p7_P : List (Nat × Nat) := [(12,14),(9,11),(10,11),(25,28),(10,14),(6,14),(2,11),(11,26),(10,27),(20,28),(11,25),(9,27),(3,11),(14,26),(8,28)]
noncomputable def p7_K : List CutV := p7_C.map (mkCut p7_Z)
theorem p7_W : ∀ c ∈ p7_K, CutP p7_R p7_T c := cutsGood p7_Y (by decide +kernel)
theorem p7_Q : p7_P.all (sepOK p7_T) = true := by decide +kernel
def p7_D3 : List StD := []
theorem p7_I3 : LevelN p7_R p7_T 3 p7_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p7_D4 : List StD := [
([w3,w4,w2,w1,w0],dL 0x0,dS 0xf0e0d0c0b0a090807060504030201,dH 0x6e6aff737269ff716aff706f65ff6e6aff6665ff6d6c67ff6b6a67ff696867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p7_C4x0 : levelOK p7_T p7_K p7_P 3 (p7_D3.map Prod.fst) ((p7_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p7_I4 : LevelN p7_R p7_T 4 p7_D4 := levelStep p7_B p7_W p7_Q p7_I3 (chunks 64 p7_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p7_C4x0
  ))
theorem p7_L : LowN p7_R p7_T 5 := lowSearch p7_B p7_I4 (by decide +kernel)
def p2_T : Nat := 0xffffcc00f800c800ffffcc00f800c800
def p2_R : List Nat := [0, 1, 2, 3, 4, 5]
def p2_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,10,14),(3,3,11),(4,12,28),(5,10,42)]
theorem p2_B : baseOK p2_T p2_R p2_E = true := by decide +kernel
theorem p2_S0 : SliceN p2_R p2_T (0x55555555555555555555555555555555,5,[1, 2, 3, 4, 5]) := mkSlice (w:=0) p2_B p3_B p3_L (by decide +kernel)
theorem p2_S1 : SliceN p2_R p2_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4, 5]) := mkSlice (w:=1) p2_B p4_B p4_L (by decide +kernel)
theorem p2_S2 : SliceN p2_R p2_T (0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0, 1, 2, 4, 5]) := mkSlice (w:=8) p2_B p5_B p5_L (by decide +kernel)
theorem p2_S3 : SliceN p2_R p2_T (0xffffffff00000000ffffffff,5,[0, 1, 2, 3, 4]) := mkSlice (w:=0) p2_B p7_B p7_L (by decide +kernel)
def p2_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1, 2, 3, 4, 5]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4, 5]),(0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0, 1, 2, 4, 5]),(0xffffffff00000000ffffffff,5,[0, 1, 2, 3, 4])]
theorem p2_Y : ∀ s ∈ p2_Z, SliceN p2_R p2_T s := by
  unfold p2_Z
  simp only [List.forall_mem_cons]
  exact ⟨p2_S0,p2_S1,p2_S2,p2_S3,by simp⟩
noncomputable def p2_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2,dC 0x3,dC 0x4]
def p2_P : List (Nat × Nat) := [(12,14),(10,11),(24,28),(9,11),(10,14),(20,28),(3,11),(12,28),(34,50),(25,27),(16,48),(10,42),(40,42),(20,52)]
noncomputable def p2_K : List CutV := p2_C.map (mkCut p2_Z)
theorem p2_W : ∀ c ∈ p2_K, CutP p2_R p2_T c := cutsGood p2_Y (by decide +kernel)
theorem p2_Q : p2_P.all (sepOK p2_T) = true := by decide +kernel
def p2_D5 : List StD := []
theorem p2_I5 : LevelN p2_R p2_T 5 p2_D5 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p2_D6 : List StD := [
([w3,w4,w2,w1,w0,w5],dL 0x4003002001,dS 0xe0d0c0b0a090807060504030201,dH 0x706f04ff6f0403ff6b6a03ff726f6704ff6d6c6967ff6b6a03ff71706f65ff6e6d6c65ff6b6a03ff69686765ff0201ff0201ff0201ff0201ff66650201)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p2_C6x0 : levelOK p2_T p2_K p2_P 5 (p2_D5.map Prod.fst) ((p2_D6.drop (0*64)).take 64) = true := by decide +kernel
theorem p2_I6 : LevelN p2_R p2_T 6 p2_D6 := levelStep p2_B p2_W p2_Q p2_I5 (chunks 64 p2_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p2_C6x0
  ))
theorem p2_L : LowN p2_R p2_T 7 := lowSearch p2_B p2_I6 (by decide +kernel)
def p9_T : Nat := 0xffe0c0c0ffe0c0c0ffe0c0c0ffe0c0c0
def p9_R : List Nat := [0, 1, 2, 3, 4]
def p9_E : List (Nat × Nat × Nat) := [(0,20,21),(1,4,6),(2,2,6),(3,16,24),(4,5,21)]
theorem p9_B : baseOK p9_T p9_R p9_E = true := by decide +kernel
def p9_Z : List SliceD := []
theorem p9_Y : ∀ s ∈ p9_Z, SliceN p9_R p9_T s := by intro s h; cases h
noncomputable def p9_C : List (Nat × List (Nat × Nat × Nat)) := []
def p9_P : List (Nat × Nat) := [(4,6),(5,6),(4,7),(2,6),(3,6),(2,7),(20,21),(17,24),(16,24),(8,24),(4,21),(17,21),(6,12),(6,20),(6,10),(5,21)]
noncomputable def p9_K : List CutV := p9_C.map (mkCut p9_Z)
theorem p9_W : ∀ c ∈ p9_K, CutP p9_R p9_T c := cutsGood p9_Y (by decide +kernel)
theorem p9_Q : p9_P.all (sepOK p9_T) = true := by decide +kernel
def p9_D3 : List StD := []
theorem p9_I3 : LevelN p9_R p9_T 3 p9_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p9_D4 : List StD := [
([w3,w4,w2,w1,w0],dL 0x0,dS 0x100f0e0d0c0b0a090807060504030201,dH 0x746eff7068ff736d68ff726e65ff716d65ff7068ff6f6e6bff6d6c6bff6a6968ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p9_C4x0 : levelOK p9_T p9_K p9_P 3 (p9_D3.map Prod.fst) ((p9_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p9_I4 : LevelN p9_R p9_T 4 p9_D4 := levelStep p9_B p9_W p9_Q p9_I3 (chunks 64 p9_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p9_C4x0
  ))
theorem p9_L : LowN p9_R p9_T 5 := lowSearch p9_B p9_I4 (by decide +kernel)
def p10_T : Nat := 0xfffaeaeafffaeaeafffaeaeafffaeaea
def p10_R : List Nat := [0, 1, 2, 3, 4]
def p10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,16,24),(4,4,20)]
theorem p10_B : baseOK p10_T p10_R p10_E = true := by decide +kernel
def p10_Z : List SliceD := []
theorem p10_Y : ∀ s ∈ p10_Z, SliceN p10_R p10_T s := by intro s h; cases h
noncomputable def p10_C : List (Nat × List (Nat × Nat × Nat)) := []
def p10_P : List (Nat × Nat) := [(0,1),(1,2),(0,3),(1,4),(0,5),(1,8),(0,9),(1,16),(0,17),(16,20),(2,6),(4,6),(6,12),(4,14),(10,24),(4,20),(6,10),(2,14),(12,20),(0,24)]
noncomputable def p10_K : List CutV := p10_C.map (mkCut p10_Z)
theorem p10_W : ∀ c ∈ p10_K, CutP p10_R p10_T c := cutsGood p10_Y (by decide +kernel)
theorem p10_Q : p10_P.all (sepOK p10_T) = true := by decide +kernel
def p10_D3 : List StD := []
theorem p10_I3 : LevelN p10_R p10_T 3 p10_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p10_D4 : List StD := [
([w3,w4,w2,w1,w0],dL 0x0,dS 0x14131211100f0e0d0c0b0a090807060504030201,dH 0x787774ff6f6eff76756eff747370ff727170ff6f6eff6d6c65ff6b6a65ff696865ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p10_C4x0 : levelOK p10_T p10_K p10_P 3 (p10_D3.map Prod.fst) ((p10_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p10_I4 : LevelN p10_R p10_T 4 p10_D4 := levelStep p10_B p10_W p10_Q p10_I3 (chunks 64 p10_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p10_C4x0
  ))
theorem p10_L : LowN p10_R p10_T 5 := lowSearch p10_B p10_I4 (by decide +kernel)
def p11_T : Nat := 0xffc88888ffc88888ffc88888ffc88888
def p11_R : List Nat := [0, 1, 2, 3, 4]
def p11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,18,22),(3,16,24),(4,6,22)]
theorem p11_B : baseOK p11_T p11_R p11_E = true := by decide +kernel
def p11_Z : List SliceD := []
theorem p11_Y : ∀ s ∈ p11_Z, SliceN p11_R p11_T s := by intro s h; cases h
noncomputable def p11_C : List (Nat × List (Nat × Nat × Nat)) := []
def p11_P : List (Nat × Nat) := [(20,22),(1,3),(2,3),(3,6),(2,7),(3,10),(2,11),(3,18),(2,19),(3,9),(1,11),(18,22),(20,24),(16,24),(8,24),(2,22),(6,22)]
noncomputable def p11_K : List CutV := p11_C.map (mkCut p11_Z)
theorem p11_W : ∀ c ∈ p11_K, CutP p11_R p11_T c := cutsGood p11_Y (by decide +kernel)
theorem p11_Q : p11_P.all (sepOK p11_T) = true := by decide +kernel
def p11_D3 : List StD := []
theorem p11_I3 : LevelN p11_R p11_T 3 p11_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p11_D4 : List StD := [
([w3,w4,w2,w1,w0],dL 0x0,dS 0x11100f0e0d0c0b0a090807060504030201,dH 0x7573ff747370ff727170ff6665ff6f6e65ff6665ff6d6c67ff6b6a67ff696867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p11_C4x0 : levelOK p11_T p11_K p11_P 3 (p11_D3.map Prod.fst) ((p11_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p11_I4 : LevelN p11_R p11_T 4 p11_D4 := levelStep p11_B p11_W p11_Q p11_I3 (chunks 64 p11_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p11_C4x0
  ))
theorem p11_L : LowN p11_R p11_T 5 := lowSearch p11_B p11_I4 (by decide +kernel)
def p12_T : Nat := 0xfca8f8a8fca8f8a8fca8f8a8fca8f8a8
def p12_R : List Nat := [0, 1, 2, 3, 4]
def p12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,10,26)]
theorem p12_B : baseOK p12_T p12_R p12_E = true := by decide +kernel
def p12_Z : List SliceD := []
theorem p12_Y : ∀ s ∈ p12_Z, SliceN p12_R p12_T s := by intro s h; cases h
noncomputable def p12_C : List (Nat × List (Nat × Nat × Nat)) := []
def p12_P : List (Nat × Nat) := [(4,5),(1,3),(0,3),(2,3),(3,10),(2,11),(3,18),(2,19),(10,12),(1,5),(3,9),(1,11),(3,17),(1,19),(5,9),(0,12),(5,17),(1,21),(4,12),(12,20),(2,26)]
noncomputable def p12_K : List CutV := p12_C.map (mkCut p12_Z)
theorem p12_W : ∀ c ∈ p12_K, CutP p12_R p12_T c := cutsGood p12_Y (by decide +kernel)
theorem p12_Q : p12_P.all (sepOK p12_T) = true := by decide +kernel
def p12_D3 : List StD := []
theorem p12_I3 : LevelN p12_R p12_T 3 p12_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p12_D4 : List StD := [
([w3,w4,w2,w1,w0],dL 0x0,dS 0x1514131211100f0e0d0c0b0a090807060504030201,dH 0x797877ff76756eff74736eff727166ff706f66ff6e6d66ff6c6b65ff6a6965ff6865ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p12_C4x0 : levelOK p12_T p12_K p12_P 3 (p12_D3.map Prod.fst) ((p12_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p12_I4 : LevelN p12_R p12_T 4 p12_D4 := levelStep p12_B p12_W p12_Q p12_I3 (chunks 64 p12_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p12_C4x0
  ))
theorem p12_L : LowN p12_R p12_T 5 := lowSearch p12_B p12_I4 (by decide +kernel)
def p13_T : Nat := 0xfffff8a8fffff8a8fffff8a8fffff8a8
def p13_R : List Nat := [0, 1, 2, 3, 4]
def p13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,0,16)]
theorem p13_B : baseOK p13_T p13_R p13_E = true := by decide +kernel
def p13_Z : List SliceD := []
theorem p13_Y : ∀ s ∈ p13_Z, SliceN p13_R p13_T s := by intro s h; cases h
noncomputable def p13_C : List (Nat × List (Nat × Nat × Nat)) := []
def p13_P : List (Nat × Nat) := [(4,5),(1,3),(0,3),(2,3),(3,10),(2,11),(1,16),(0,16),(10,12),(1,5),(3,9),(1,11),(2,16),(5,9),(0,12),(4,16),(8,16),(4,12)]
noncomputable def p13_K : List CutV := p13_C.map (mkCut p13_Z)
theorem p13_W : ∀ c ∈ p13_K, CutP p13_R p13_T c := cutsGood p13_Y (by decide +kernel)
theorem p13_Q : p13_P.all (sepOK p13_T) = true := by decide +kernel
def p13_D3 : List StD := []
theorem p13_I3 : LevelN p13_R p13_T 3 p13_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p13_D4 : List StD := [
([w3,w4,w2,w1,w0],dL 0x0,dS 0x1211100f0e0d0c0b0a090807060504030201,dH 0x76756cff746e6cff73726eff716c66ff706f66ff6e6d66ff6c6b65ff6a6965ff6865ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p13_C4x0 : levelOK p13_T p13_K p13_P 3 (p13_D3.map Prod.fst) ((p13_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p13_I4 : LevelN p13_R p13_T 4 p13_D4 := levelStep p13_B p13_W p13_Q p13_I3 (chunks 64 p13_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p13_C4x0
  ))
theorem p13_L : LowN p13_R p13_T 5 := lowSearch p13_B p13_I4 (by decide +kernel)
def p8_T : Nat := 0xfffffca8f8a8f8a8fffffca8f8a8f8a8
def p8_R : List Nat := [0, 1, 2, 3, 4, 5]
def p8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,32,48),(5,10,42)]
theorem p8_B : baseOK p8_T p8_R p8_E = true := by decide +kernel
theorem p8_S0 : SliceN p8_R p8_T (0x55555555555555555555555555555555,5,[1, 2, 3, 4, 5]) := mkSlice (w:=0) p8_B p9_B p9_L (by decide +kernel)
theorem p8_S1 : SliceN p8_R p8_T (0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4, 5]) := mkSlice (w:=2) p8_B p10_B p10_L (by decide +kernel)
theorem p8_S2 : SliceN p8_R p8_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0, 1, 3, 4, 5]) := mkSlice (w:=0) p8_B p11_B p11_L (by decide +kernel)
theorem p8_S3 : SliceN p8_R p8_T (0xffff0000ffff0000ffff0000ffff,5,[0, 1, 2, 3, 5]) := mkSlice (w:=0) p8_B p12_B p12_L (by decide +kernel)
theorem p8_S4 : SliceN p8_R p8_T (0xffff0000ffff0000ffff0000ffff0000,5,[0, 1, 2, 3, 5]) := mkSlice (w:=16) p8_B p13_B p13_L (by decide +kernel)
def p8_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1, 2, 3, 4, 5]),(0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4, 5]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0, 1, 3, 4, 5]),(0xffff0000ffff0000ffff0000ffff,5,[0, 1, 2, 3, 5]),(0xffff0000ffff0000ffff0000ffff0000,5,[0, 1, 2, 3, 5])]
theorem p8_Y : ∀ s ∈ p8_Z, SliceN p8_R p8_T s := by
  unfold p8_Z
  simp only [List.forall_mem_cons]
  exact ⟨p8_S0,p8_S1,p8_S2,p8_S3,p8_S4,by simp⟩
noncomputable def p8_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2,dC 0x3,dC 0x4,dC 0x5]
def p8_P : List (Nat × Nat) := [(40,42),(4,5),(1,3),(2,3),(8,12),(1,5),(4,12),(10,11),(18,19),(34,35),(10,14),(17,19),(17,21),(33,37),(32,48),(40,56),(20,28),(16,48),(10,42),(34,42)]
noncomputable def p8_K : List CutV := p8_C.map (mkCut p8_Z)
theorem p8_W : ∀ c ∈ p8_K, CutP p8_R p8_T c := cutsGood p8_Y (by decide +kernel)
theorem p8_Q : p8_P.all (sepOK p8_T) = true := by decide +kernel
def p8_D5 : List StD := []
theorem p8_I5 : LevelN p8_R p8_T 5 p8_D5 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p8_D6 : List StD := [
([w3,w4,w2,w1,w0,w5],dL 0x5004003002001,dS 0x14131211100f0e0d0c0b0a090807060504030201,dH 0x77730504ff7877766bff7574736bff726903ff716903ff6a6903ff676502ff706502ff676502ff6f69650302ff6e6601ff6d6601ff6c6b6601ff6a696866ff68676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p8_C6x0 : levelOK p8_T p8_K p8_P 5 (p8_D5.map Prod.fst) ((p8_D6.drop (0*64)).take 64) = true := by decide +kernel
theorem p8_I6 : LevelN p8_R p8_T 6 p8_D6 := levelStep p8_B p8_W p8_Q p8_I5 (chunks 64 p8_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p8_C6x0
  ))
theorem p8_L : LowN p8_R p8_T 7 := lowSearch p8_B p8_I6 (by decide +kernel)
def p15_T : Nat := 0xfff0e0e0fff0e0e0fff0e0e0fff0e0e0
def p15_R : List Nat := [0, 1, 2, 3, 4]
def p15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,16,24),(4,4,20)]
theorem p15_B : baseOK p15_T p15_R p15_E = true := by decide +kernel
theorem p15_S0 : SliceN p15_R p15_T (0x55555555555555555555555555555555,4,[1, 2, 3, 4]) := mkSlice (w:=0) p15_B p6_B p6_L (by decide +kernel)
def p15_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1, 2, 3, 4])]
theorem p15_Y : ∀ s ∈ p15_Z, SliceN p15_R p15_T s := by
  unfold p15_Z
  simp only [List.forall_mem_cons]
  exact ⟨p15_S0,by simp⟩
noncomputable def p15_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p15_P : List (Nat × Nat) := [(4,5)]
noncomputable def p15_K : List CutV := p15_C.map (mkCut p15_Z)
theorem p15_W : ∀ c ∈ p15_K, CutP p15_R p15_T c := cutsGood p15_Y (by decide +kernel)
theorem p15_Q : p15_P.all (sepOK p15_T) = true := by decide +kernel
def p15_D3 : List StD := []
theorem p15_I3 : LevelN p15_R p15_T 3 p15_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p15_D4 : List StD := [
([w3,w4,w2,w1,w0],dL 0x1,dS 0x1,dH 0x1ff01ff01ff01ff01ff01ff01ff01ff01ff6501)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p15_C4x0 : levelOK p15_T p15_K p15_P 3 (p15_D3.map Prod.fst) ((p15_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p15_I4 : LevelN p15_R p15_T 4 p15_D4 := levelStep p15_B p15_W p15_Q p15_I3 (chunks 64 p15_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p15_C4x0
  ))
theorem p15_L : LowN p15_R p15_T 5 := lowSearch p15_B p15_I4 (by decide +kernel)
def p16_T : Nat := 0xfff8c8c8fff8c8c8fff8c8c8fff8c8c8
def p16_R : List Nat := [0, 1, 2, 3, 4]
def p16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,16,24),(4,4,20)]
theorem p16_B : baseOK p16_T p16_R p16_E = true := by decide +kernel
def p16_Z : List SliceD := []
theorem p16_Y : ∀ s ∈ p16_Z, SliceN p16_R p16_T s := by intro s h; cases h
noncomputable def p16_C : List (Nat × List (Nat × Nat × Nat)) := []
def p16_P : List (Nat × Nat) := [(4,6),(1,3),(2,3),(17,20),(2,6),(3,10),(2,11),(3,18),(2,19),(3,9),(1,11),(3,17),(1,19),(6,10),(2,14),(6,18),(0,20),(4,20),(12,20),(0,24)]
noncomputable def p16_K : List CutV := p16_C.map (mkCut p16_Z)
theorem p16_W : ∀ c ∈ p16_K, CutP p16_R p16_T c := cutsGood p16_Y (by decide +kernel)
theorem p16_Q : p16_P.all (sepOK p16_T) = true := by decide +kernel
def p16_D3 : List StD := []
theorem p16_I3 : LevelN p16_R p16_T 3 p16_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p16_D4 : List StD := [
([w3,w4,w2,w1,w0],dL 0x0,dS 0x14131211100f0e0d0c0b0a090807060504030201,dH 0x787776ff757469ff737269ff717065ff6f6e65ff6665ff6d6c67ff6b6a67ff696867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p16_C4x0 : levelOK p16_T p16_K p16_P 3 (p16_D3.map Prod.fst) ((p16_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p16_I4 : LevelN p16_R p16_T 4 p16_D4 := levelStep p16_B p16_W p16_Q p16_I3 (chunks 64 p16_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p16_C4x0
  ))
theorem p16_L : LowN p16_R p16_T 5 := lowSearch p16_B p16_I4 (by decide +kernel)
def p17_T : Nat := 0xfffffc88fffffc88fffffc88fffffc88
def p17_R : List Nat := [0, 1, 2, 3, 4]
def p17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,2,10),(4,0,16)]
theorem p17_B : baseOK p17_T p17_R p17_E = true := by decide +kernel
def p17_Z : List SliceD := []
theorem p17_Y : ∀ s ∈ p17_Z, SliceN p17_R p17_T s := by intro s h; cases h
noncomputable def p17_C : List (Nat × List (Nat × Nat × Nat)) := []
def p17_P : List (Nat × Nat) := [(8,10),(1,3),(2,3),(3,6),(2,7),(5,12),(2,10),(1,16),(0,16),(3,5),(1,7),(2,16),(6,10),(0,12),(4,16),(8,12),(8,16)]
noncomputable def p17_K : List CutV := p17_C.map (mkCut p17_Z)
theorem p17_W : ∀ c ∈ p17_K, CutP p17_R p17_T c := cutsGood p17_Y (by decide +kernel)
theorem p17_Q : p17_P.all (sepOK p17_T) = true := by decide +kernel
def p17_D3 : List StD := []
theorem p17_I3 : LevelN p17_R p17_T 3 p17_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p17_D4 : List StD := [
([w3,w4,w2,w1,w0],dL 0x0,dS 0x11100f0e0d0c0b0a090807060504030201,dH 0x756d6bff74736dff72716bff706d65ff6665ff6f6e65ff6d6c67ff6b6a67ff696867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p17_C4x0 : levelOK p17_T p17_K p17_P 3 (p17_D3.map Prod.fst) ((p17_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p17_I4 : LevelN p17_R p17_T 4 p17_D4 := levelStep p17_B p17_W p17_Q p17_I3 (chunks 64 p17_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p17_C4x0
  ))
theorem p17_L : LowN p17_R p17_T 5 := lowSearch p17_B p17_I4 (by decide +kernel)
def p14_T : Nat := 0xffffff88fc88fc88ffffff88fc88fc88
def p14_R : List Nat := [0, 1, 2, 3, 4, 5]
def p14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,2,10),(4,32,48),(5,8,40)]
theorem p14_B : baseOK p14_T p14_R p14_E = true := by decide +kernel
theorem p14_S0 : SliceN p14_R p14_T (0x55555555555555555555555555555555,5,[1, 2, 3, 4, 5]) := mkSlice (w:=0) p14_B p15_B p15_L (by decide +kernel)
theorem p14_S1 : SliceN p14_R p14_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4, 5]) := mkSlice (w:=1) p14_B p10_B p10_L (by decide +kernel)
theorem p14_S2 : SliceN p14_R p14_T (0x11111111111111111111111111111111,4,[2, 3, 4, 5]) := mkSlice (w:=0) p14_B p6_B p6_L (by decide +kernel)
theorem p14_S3 : SliceN p14_R p14_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0, 1, 3, 4, 5]) := mkSlice (w:=0) p14_B p16_B p16_L (by decide +kernel)
theorem p14_S4 : SliceN p14_R p14_T (0xffff000000000000ffff,4,[0, 1, 2, 3]) := mkSlice (w:=0) p14_B p6_B p6_L (by decide +kernel)
theorem p14_S5 : SliceN p14_R p14_T (0xffff0000ffff0000ffff0000ffff0000,5,[0, 1, 2, 3, 5]) := mkSlice (w:=16) p14_B p17_B p17_L (by decide +kernel)
def p14_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1, 2, 3, 4, 5]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4, 5]),(0x11111111111111111111111111111111,4,[2, 3, 4, 5]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0, 1, 3, 4, 5]),(0xffff000000000000ffff,4,[0, 1, 2, 3]),(0xffff0000ffff0000ffff0000ffff0000,5,[0, 1, 2, 3, 5])]
theorem p14_Y : ∀ s ∈ p14_Z, SliceN p14_R p14_T s := by
  unfold p14_Z
  simp only [List.forall_mem_cons]
  exact ⟨p14_S0,p14_S1,p14_S2,p14_S3,p14_S4,p14_S5,by simp⟩
noncomputable def p14_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2,dC 0x3,dC 0x4,dC 0x5,dC 0x6]
def p14_P : List (Nat × Nat) := [(8,10),(2,3),(8,12),(5,7),(17,19),(33,35),(2,10),(8,13),(8,28),(12,24),(8,40),(16,48),(1,12),(0,12),(3,18),(2,19),(3,34),(12,16),(0,28),(24,28),(20,48)]
noncomputable def p14_K : List CutV := p14_C.map (mkCut p14_Z)
theorem p14_W : ∀ c ∈ p14_K, CutP p14_R p14_T c := cutsGood p14_Y (by decide +kernel)
theorem p14_Q : p14_P.all (sepOK p14_T) = true := by decide +kernel
def p14_D4 : List StD := []
theorem p14_I4 : LevelN p14_R p14_T 4 p14_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p14_D5 : List StD := [
([w23,w3,w4,w1,w0,w5],dL 0x0,dS 0x1312060511100f0e0d0c0b0a09070401030802,dH 0x6e6dff6e6dff777670ff7568ff7468ff6968ff736d65ff727165ff706f65ff6968ff6e6d67ff6c6b67ff6aff696867ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p14_C5x0 : levelOK p14_T p14_K p14_P 4 (p14_D4.map Prod.fst) ((p14_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p14_I5 : LevelN p14_R p14_T 5 p14_D5 := levelStep p14_B p14_W p14_Q p14_I4 (chunks 64 p14_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p14_C5x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p14_D6 : List StD := [
([w3,w4,w2,w1,w0,w5],dL 0x6005004003002001,dS 0xc0b15140e07060504030201,dH 0x6f0605ff706f05ff0605ff6e0504ff6d6704ff6c6b6704ff6a6503ff696503ff686503ff68676503ff0201ff0201ff0201ff0201ff66650201)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p14_C6x0 : levelOK p14_T p14_K p14_P 5 (p14_D5.map Prod.fst) ((p14_D6.drop (0*64)).take 64) = true := by decide +kernel
theorem p14_I6 : LevelN p14_R p14_T 6 p14_D6 := levelStep p14_B p14_W p14_Q p14_I5 (chunks 64 p14_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p14_C6x0
  ))
theorem p14_L : LowN p14_R p14_T 7 := lowSearch p14_B p14_I6 (by decide +kernel)
def p20_T : Nat := 0xf8c8f8c8f8c8f8c8f8c8f8c8f8c8f8c8
def p20_R : List Nat := [0, 1, 2, 3]
def p20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,4,12)]
theorem p20_B : baseOK p20_T p20_R p20_E = true := by decide +kernel
def p20_Z : List SliceD := []
theorem p20_Y : ∀ s ∈ p20_Z, SliceN p20_R p20_T s := by intro s h; cases h
noncomputable def p20_C : List (Nat × List (Nat × Nat × Nat)) := []
def p20_P : List (Nat × Nat) := [(4,6),(1,3),(2,3),(9,12),(2,6),(3,10),(2,11),(3,9),(1,11),(6,10),(0,12)]
noncomputable def p20_K : List CutV := p20_C.map (mkCut p20_Z)
theorem p20_W : ∀ c ∈ p20_K, CutP p20_R p20_T c := cutsGood p20_Y (by decide +kernel)
theorem p20_Q : p20_P.all (sepOK p20_T) = true := by decide +kernel
def p20_D2 : List StD := []
theorem p20_I2 : LevelN p20_R p20_T 2 p20_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p20_D3 : List StD := [
([w3,w4,w2,w1],dL 0x0,dS 0xb0a090807060504030201,dH 0x6f6e69ff6d6c65ff6665ff6b6a67ff696867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p20_C3x0 : levelOK p20_T p20_K p20_P 2 (p20_D2.map Prod.fst) ((p20_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p20_I3 : LevelN p20_R p20_T 3 p20_D3 := levelStep p20_B p20_W p20_Q p20_I2 (chunks 64 p20_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p20_C3x0
  ))
theorem p20_L : LowN p20_R p20_T 4 := lowSearch p20_B p20_I3 (by decide +kernel)
def p19_T : Nat := 0xff80c080ff80c080ff80c080ff80c080
def p19_R : List Nat := [0, 1, 2, 3, 4]
def p19_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,8,24)]
theorem p19_B : baseOK p19_T p19_R p19_E = true := by decide +kernel
theorem p19_S0 : SliceN p19_R p19_T (0xcccccccccccccccccccccccccccccccc,4,[0, 2, 3, 4]) := mkSlice (w:=2) p19_B p20_B p20_L (by decide +kernel)
def p19_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0, 2, 3, 4])]
theorem p19_Y : ∀ s ∈ p19_Z, SliceN p19_R p19_T s := by
  unfold p19_Z
  simp only [List.forall_mem_cons]
  exact ⟨p19_S0,by simp⟩
noncomputable def p19_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p19_P : List (Nat × Nat) := [(12,14),(5,7),(10,14),(3,7),(6,7),(17,24),(6,14),(7,22),(6,23)]
noncomputable def p19_K : List CutV := p19_C.map (mkCut p19_Z)
theorem p19_W : ∀ c ∈ p19_K, CutP p19_R p19_T c := cutsGood p19_Y (by decide +kernel)
theorem p19_Q : p19_P.all (sepOK p19_T) = true := by decide +kernel
def p19_D3 : List StD := []
theorem p19_I3 : LevelN p19_R p19_T 3 p19_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p19_D4 : List StD := [
([w3,w4,w2,w1,w0],dL 0x1,dS 0x90807060504030201,dH 0x1ff01ff01ff01ff01ff01ff6d6c69ff6b6a69ff6867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p19_C4x0 : levelOK p19_T p19_K p19_P 3 (p19_D3.map Prod.fst) ((p19_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p19_I4 : LevelN p19_R p19_T 4 p19_D4 := levelStep p19_B p19_W p19_Q p19_I3 (chunks 64 p19_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p19_C4x0
  ))
theorem p19_L : LowN p19_R p19_T 5 := lowSearch p19_B p19_I4 (by decide +kernel)
def p21_T : Nat := 0xff88c888ff88c888ff88c888ff88c888
def p21_R : List Nat := [0, 1, 2, 3, 4]
def p21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,8,24)]
theorem p21_B : baseOK p21_T p21_R p21_E = true := by decide +kernel
def p21_Z : List SliceD := []
theorem p21_Y : ∀ s ∈ p21_Z, SliceN p21_R p21_T s := by intro s h; cases h
noncomputable def p21_C : List (Nat × List (Nat × Nat × Nat)) := []
def p21_P : List (Nat × Nat) := [(12,14),(1,3),(2,3),(3,6),(2,7),(3,10),(2,11),(3,18),(2,19),(3,17),(1,19),(16,24),(6,14),(10,14),(12,24),(8,24)]
noncomputable def p21_K : List CutV := p21_C.map (mkCut p21_Z)
theorem p21_W : ∀ c ∈ p21_K, CutP p21_R p21_T c := cutsGood p21_Y (by decide +kernel)
theorem p21_Q : p21_P.all (sepOK p21_T) = true := by decide +kernel
def p21_D3 : List StD := []
theorem p21_I3 : LevelN p21_R p21_T 3 p21_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p21_D4 : List StD := [
([w3,w4,w2,w1,w0],dL 0x0,dS 0x100f0e0d0c0b0a090807060504030201,dH 0x7170ff747372ff7170ff6f6e65ff6665ff6665ff6d6c67ff6b6a67ff696867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p21_C4x0 : levelOK p21_T p21_K p21_P 3 (p21_D3.map Prod.fst) ((p21_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p21_I4 : LevelN p21_R p21_T 4 p21_D4 := levelStep p21_B p21_W p21_Q p21_I3 (chunks 64 p21_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p21_C4x0
  ))
theorem p21_L : LowN p21_R p21_T 5 := lowSearch p21_B p21_I4 (by decide +kernel)
def p22_T : Nat := 0xffa8f8a8ffa8f8a8ffa8f8a8ffa8f8a8
def p22_R : List Nat := [0, 1, 2, 3, 4]
def p22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,8,24)]
theorem p22_B : baseOK p22_T p22_R p22_E = true := by decide +kernel
def p22_Z : List SliceD := []
theorem p22_Y : ∀ s ∈ p22_Z, SliceN p22_R p22_T s := by intro s h; cases h
noncomputable def p22_C : List (Nat × List (Nat × Nat × Nat)) := []
def p22_P : List (Nat × Nat) := [(4,5),(1,3),(0,3),(2,3),(3,10),(2,11),(3,18),(2,19),(10,12),(1,5),(3,9),(1,11),(3,17),(1,19),(5,9),(0,12),(5,17),(1,21),(4,12),(12,20),(0,24)]
noncomputable def p22_K : List CutV := p22_C.map (mkCut p22_Z)
theorem p22_W : ∀ c ∈ p22_K, CutP p22_R p22_T c := cutsGood p22_Y (by decide +kernel)
theorem p22_Q : p22_P.all (sepOK p22_T) = true := by decide +kernel
def p22_D3 : List StD := []
theorem p22_I3 : LevelN p22_R p22_T 3 p22_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p22_D4 : List StD := [
([w3,w4,w2,w1,w0],dL 0x0,dS 0x1514131211100f0e0d0c0b0a090807060504030201,dH 0x797877ff76756eff74736eff727166ff706f66ff6e6d66ff6c6b65ff6a6965ff6865ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p22_C4x0 : levelOK p22_T p22_K p22_P 3 (p22_D3.map Prod.fst) ((p22_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p22_I4 : LevelN p22_R p22_T 4 p22_D4 := levelStep p22_B p22_W p22_Q p22_I3 (chunks 64 p22_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p22_C4x0
  ))
theorem p22_L : LowN p22_R p22_T 5 := lowSearch p22_B p22_I4 (by decide +kernel)
def p23_T : Nat := 0xf080a080f080a080f080a080f080a080
def p23_R : List Nat := [0, 1, 2, 3, 4]
def p23_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,12,28)]
theorem p23_B : baseOK p23_T p23_R p23_E = true := by decide +kernel
def p23_Z : List SliceD := []
theorem p23_Y : ∀ s ∈ p23_Z, SliceN p23_R p23_T s := by intro s h; cases h
noncomputable def p23_C : List (Nat × List (Nat × Nat × Nat)) := []
def p23_P : List (Nat × Nat) := [(12,13),(5,7),(4,7),(24,28),(2,7),(6,7),(7,22),(6,23),(1,7),(22,28),(5,13),(7,21),(5,23),(3,7),(13,21),(4,28)]
noncomputable def p23_K : List CutV := p23_C.map (mkCut p23_Z)
theorem p23_W : ∀ c ∈ p23_K, CutP p23_R p23_T c := cutsGood p23_Y (by decide +kernel)
theorem p23_Q : p23_P.all (sepOK p23_T) = true := by decide +kernel
def p23_D3 : List StD := []
theorem p23_I3 : LevelN p23_R p23_T 3 p23_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p23_D4 : List StD := [
([w3,w4,w2,w1,w0],dL 0x0,dS 0x100f0e0d0c0b0a090807060504030201,dH 0x74736fff7268ff7268ff717066ff6f6e66ff6d6866ff6c6b65ff6a65ff696865ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p23_C4x0 : levelOK p23_T p23_K p23_P 3 (p23_D3.map Prod.fst) ((p23_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p23_I4 : LevelN p23_R p23_T 4 p23_D4 := levelStep p23_B p23_W p23_Q p23_I3 (chunks 64 p23_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p23_C4x0
  ))
theorem p23_L : LowN p23_R p23_T 5 := lowSearch p23_B p23_I4 (by decide +kernel)
def p18_T : Nat := 0xffffa080f080a080ffffa080f080a080
def p18_R : List Nat := [0, 1, 2, 3, 4, 5]
def p18_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,12,28),(5,16,48)]
theorem p18_B : baseOK p18_T p18_R p18_E = true := by decide +kernel
theorem p18_S0 : SliceN p18_R p18_T (0x33333333333333333333333333333333,5,[0, 2, 3, 4, 5]) := mkSlice (w:=0) p18_B p19_B p19_L (by decide +kernel)
theorem p18_S1 : SliceN p18_R p18_T (0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4, 5]) := mkSlice (w:=2) p18_B p21_B p21_L (by decide +kernel)
theorem p18_S2 : SliceN p18_R p18_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0, 1, 3, 4, 5]) := mkSlice (w:=4) p18_B p22_B p22_L (by decide +kernel)
theorem p18_S3 : SliceN p18_R p18_T (0xffffffff00000000ffffffff,5,[0, 1, 2, 3, 4]) := mkSlice (w:=0) p18_B p23_B p23_L (by decide +kernel)
def p18_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0, 2, 3, 4, 5]),(0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4, 5]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0, 1, 3, 4, 5]),(0xffffffff00000000ffffffff,5,[0, 1, 2, 3, 4])]
theorem p18_Y : ∀ s ∈ p18_Z, SliceN p18_R p18_T s := by
  unfold p18_Z
  simp only [List.forall_mem_cons]
  exact ⟨p18_S0,p18_S1,p18_S2,p18_S3,by simp⟩
noncomputable def p18_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2,dC 0x3,dC 0x4]
def p18_P : List (Nat × Nat) := [(5,7),(24,28),(3,7),(20,28),(6,7),(5,13),(12,13),(12,28),(33,49),(22,23),(16,48),(17,49),(38,39),(35,39),(24,56),(37,45),(21,23),(22,28)]
noncomputable def p18_K : List CutV := p18_C.map (mkCut p18_Z)
theorem p18_W : ∀ c ∈ p18_K, CutP p18_R p18_T c := cutsGood p18_Y (by decide +kernel)
theorem p18_Q : p18_P.all (sepOK p18_T) = true := by decide +kernel
def p18_D4 : List StD := []
theorem p18_I4 : LevelN p18_R p18_T 4 p18_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p18_D5 : List StD := [
([w9,w3,w4,w2,w1,w0],dL 0x0,dS 0x1207080406020311010a05,dH 0x6c6bff6a69ff6a69ff6867ff6f6b67ff6a69ff6665ff6e65ff6a69ff6e65ff6dff6c6bff6a69ff6867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p18_C5x0 : levelOK p18_T p18_K p18_P 4 (p18_D4.map Prod.fst) ((p18_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p18_I5 : LevelN p18_R p18_T 5 p18_D5 := levelStep p18_B p18_W p18_Q p18_I4 (chunks 64 p18_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p18_C5x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p18_D6 : List StD := [
([w3,w4,w2,w1,w0,w5],dL 0x4003002001,dS 0x100f0e0d0c0b0a090807060504030201,dH 0x6f6d04ff74736f68ff6d6c6a68ff726603ff676603ff676603ff0201ff0201ff0201ff0201ff71706f69ff6e6d6c69ff6b6a6968ff676603ff650201)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p18_C6x0 : levelOK p18_T p18_K p18_P 5 (p18_D5.map Prod.fst) ((p18_D6.drop (0*64)).take 64) = true := by decide +kernel
theorem p18_I6 : LevelN p18_R p18_T 6 p18_D6 := levelStep p18_B p18_W p18_Q p18_I5 (chunks 64 p18_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p18_C6x0
  ))
theorem p18_L : LowN p18_R p18_T 7 := lowSearch p18_B p18_I6 (by decide +kernel)
def p25_T : Nat := 0xffe0f0e0ffe0f0e0ffe0f0e0ffe0f0e0
def p25_R : List Nat := [0, 1, 2, 3, 4]
def p25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,4,12),(4,8,24)]
theorem p25_B : baseOK p25_T p25_R p25_E = true := by decide +kernel
theorem p25_S0 : SliceN p25_R p25_T (0x55555555555555555555555555555555,4,[1, 2, 3, 4]) := mkSlice (w:=0) p25_B p20_B p20_L (by decide +kernel)
def p25_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1, 2, 3, 4])]
theorem p25_Y : ∀ s ∈ p25_Z, SliceN p25_R p25_T s := by
  unfold p25_Z
  simp only [List.forall_mem_cons]
  exact ⟨p25_S0,by simp⟩
noncomputable def p25_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p25_P : List (Nat × Nat) := [(4,5)]
noncomputable def p25_K : List CutV := p25_C.map (mkCut p25_Z)
theorem p25_W : ∀ c ∈ p25_K, CutP p25_R p25_T c := cutsGood p25_Y (by decide +kernel)
theorem p25_Q : p25_P.all (sepOK p25_T) = true := by decide +kernel
def p25_D3 : List StD := []
theorem p25_I3 : LevelN p25_R p25_T 3 p25_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p25_D4 : List StD := [
([w3,w4,w2,w1,w0],dL 0x1,dS 0x1,dH 0x1ff01ff01ff01ff01ff01ff01ff01ff01ff6501)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p25_C4x0 : levelOK p25_T p25_K p25_P 3 (p25_D3.map Prod.fst) ((p25_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p25_I4 : LevelN p25_R p25_T 4 p25_D4 := levelStep p25_B p25_W p25_Q p25_I3 (chunks 64 p25_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p25_C4x0
  ))
theorem p25_L : LowN p25_R p25_T 5 := lowSearch p25_B p25_I4 (by decide +kernel)
def p26_T : Nat := 0xffeafaeaffeafaeaffeafaeaffeafaea
def p26_R : List Nat := [0, 1, 2, 3, 4]
def p26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12),(4,8,24)]
theorem p26_B : baseOK p26_T p26_R p26_E = true := by decide +kernel
def p26_Z : List SliceD := []
theorem p26_Y : ∀ s ∈ p26_Z, SliceN p26_R p26_T s := by intro s h; cases h
noncomputable def p26_C : List (Nat × List (Nat × Nat × Nat)) := []
def p26_P : List (Nat × Nat) := [(0,1),(1,2),(0,3),(1,4),(0,5),(1,8),(0,9),(1,16),(0,17),(8,12),(2,6),(4,6),(18,24),(4,12),(6,20),(4,22),(6,18),(2,22),(12,20),(0,24)]
noncomputable def p26_K : List CutV := p26_C.map (mkCut p26_Z)
theorem p26_W : ∀ c ∈ p26_K, CutP p26_R p26_T c := cutsGood p26_Y (by decide +kernel)
theorem p26_Q : p26_P.all (sepOK p26_T) = true := by decide +kernel
def p26_D3 : List StD := []
theorem p26_I3 : LevelN p26_R p26_T 3 p26_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p26_D4 : List StD := [
([w3,w4,w2,w1,w0],dL 0x0,dS 0x14131211100f0e0d0c0b0a090807060504030201,dH 0x787772ff76756eff6f6eff747370ff727170ff6f6eff6d6c65ff6b6a65ff696865ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p26_C4x0 : levelOK p26_T p26_K p26_P 3 (p26_D3.map Prod.fst) ((p26_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p26_I4 : LevelN p26_R p26_T 4 p26_D4 := levelStep p26_B p26_W p26_Q p26_I3 (chunks 64 p26_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p26_C4x0
  ))
theorem p26_L : LowN p26_R p26_T 5 := lowSearch p26_B p26_I4 (by decide +kernel)
def p27_T : Nat := 0xfa88fa88fa88fa88fa88fa88fa88fa88
def p27_R : List Nat := [0, 1, 2, 3]
def p27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,1,9)]
theorem p27_B : baseOK p27_T p27_R p27_E = true := by decide +kernel
def p27_Z : List SliceD := []
theorem p27_Y : ∀ s ∈ p27_Z, SliceN p27_R p27_T s := by intro s h; cases h
noncomputable def p27_C : List (Nat × List (Nat × Nat × Nat)) := []
def p27_P : List (Nat × Nat) := [(8,9),(1,3),(0,3),(3,6),(2,7),(2,3),(3,5),(1,7),(6,12),(1,9),(5,9),(0,12)]
noncomputable def p27_K : List CutV := p27_C.map (mkCut p27_Z)
theorem p27_W : ∀ c ∈ p27_K, CutP p27_R p27_T c := cutsGood p27_Y (by decide +kernel)
theorem p27_Q : p27_P.all (sepOK p27_T) = true := by decide +kernel
def p27_D2 : List StD := []
theorem p27_I2 : LevelN p27_R p27_T 2 p27_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p27_D3 : List StD := [
([w3,w4,w2,w1],dL 0x0,dS 0xc0b0a090807060504030201,dH 0x706f6eff6e6d66ff6c6b66ff6a65ff696865ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p27_C3x0 : levelOK p27_T p27_K p27_P 2 (p27_D2.map Prod.fst) ((p27_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p27_I3 : LevelN p27_R p27_T 3 p27_D3 := levelStep p27_B p27_W p27_Q p27_I2 (chunks 64 p27_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p27_C3x0
  ))
theorem p27_L : LowN p27_R p27_T 4 := lowSearch p27_B p27_I3 (by decide +kernel)
def p28_T : Nat := 0xfffffa88fffffa88fffffa88fffffa88
def p28_R : List Nat := [0, 1, 2, 3, 4]
def p28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,1,9),(4,0,16)]
theorem p28_B : baseOK p28_T p28_R p28_E = true := by decide +kernel
def p28_Z : List SliceD := []
theorem p28_Y : ∀ s ∈ p28_Z, SliceN p28_R p28_T s := by intro s h; cases h
noncomputable def p28_C : List (Nat × List (Nat × Nat × Nat)) := []
def p28_P : List (Nat × Nat) := [(8,9),(1,3),(0,3),(3,6),(2,7),(2,3),(1,16),(0,16),(3,5),(1,7),(6,12),(1,9),(2,16),(5,9),(0,12),(4,16),(8,12),(8,16)]
noncomputable def p28_K : List CutV := p28_C.map (mkCut p28_Z)
theorem p28_W : ∀ c ∈ p28_K, CutP p28_R p28_T c := cutsGood p28_Y (by decide +kernel)
theorem p28_Q : p28_P.all (sepOK p28_T) = true := by decide +kernel
def p28_D3 : List StD := []
theorem p28_I3 : LevelN p28_R p28_T 3 p28_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p28_D4 : List StD := [
([w3,w4,w2,w1,w0],dL 0x0,dS 0x1211100f0e0d0c0b0a090807060504030201,dH 0x76706cff75746cff737270ff716c66ff706f66ff6e6d66ff6c6b65ff6a65ff696865ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p28_C4x0 : levelOK p28_T p28_K p28_P 3 (p28_D3.map Prod.fst) ((p28_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p28_I4 : LevelN p28_R p28_T 4 p28_D4 := levelStep p28_B p28_W p28_Q p28_I3 (chunks 64 p28_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p28_C4x0
  ))
theorem p28_L : LowN p28_R p28_T 5 := lowSearch p28_B p28_I4 (by decide +kernel)
def p24_T : Nat := 0xfffffa88ff88fa88fffffa88ff88fa88
def p24_R : List Nat := [0, 1, 2, 3, 4, 5]
def p24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,1,9),(4,8,24),(5,16,48)]
theorem p24_B : baseOK p24_T p24_R p24_E = true := by decide +kernel
theorem p24_S0 : SliceN p24_R p24_T (0x33333333333333333333333333333333,5,[0, 2, 3, 4, 5]) := mkSlice (w:=0) p24_B p25_B p25_L (by decide +kernel)
theorem p24_S1 : SliceN p24_R p24_T (0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4, 5]) := mkSlice (w:=2) p24_B p26_B p26_L (by decide +kernel)
theorem p24_S2 : SliceN p24_R p24_T (0x11111111111111111111111111111111,4,[2, 3, 4, 5]) := mkSlice (w:=0) p24_B p20_B p20_L (by decide +kernel)
theorem p24_S3 : SliceN p24_R p24_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0, 1, 3, 4, 5]) := mkSlice (w:=0) p24_B p22_B p22_L (by decide +kernel)
theorem p24_S4 : SliceN p24_R p24_T (0xffff000000000000ffff,4,[0, 1, 2, 3]) := mkSlice (w:=0) p24_B p27_B p27_L (by decide +kernel)
theorem p24_S5 : SliceN p24_R p24_T (0xffffffff00000000ffffffff00000000,5,[0, 1, 2, 3, 4]) := mkSlice (w:=32) p24_B p28_B p28_L (by decide +kernel)
def p24_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0, 2, 3, 4, 5]),(0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4, 5]),(0x11111111111111111111111111111111,4,[2, 3, 4, 5]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0, 1, 3, 4, 5]),(0xffff000000000000ffff,4,[0, 1, 2, 3]),(0xffffffff00000000ffffffff00000000,5,[0, 1, 2, 3, 4])]
theorem p24_Y : ∀ s ∈ p24_Z, SliceN p24_R p24_T s := by
  unfold p24_Z
  simp only [List.forall_mem_cons]
  exact ⟨p24_S0,p24_S1,p24_S2,p24_S3,p24_S4,p24_S5,by simp⟩
noncomputable def p24_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2,dC 0x3,dC 0x4,dC 0x5,dC 0x6]
def p24_P : List (Nat × Nat) := [(1,3),(8,12),(2,3),(6,7),(8,9),(18,19),(34,35),(1,9),(8,14),(8,24),(32,48),(8,44),(12,40),(2,12),(0,12),(3,17),(3,33),(1,35),(12,32),(0,44),(36,48)]
noncomputable def p24_K : List CutV := p24_C.map (mkCut p24_Z)
theorem p24_W : ∀ c ∈ p24_K, CutP p24_R p24_T c := cutsGood p24_Y (by decide +kernel)
theorem p24_Q : p24_P.all (sepOK p24_T) = true := by decide +kernel
def p24_D4 : List StD := []
theorem p24_I4 : LevelN p24_R p24_T 4 p24_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p24_D5 : List StD := [
([w23,w3,w4,w1,w0,w5],dL 0x0,dS 0x14131211100f0e07060d0c0b0a080109030502,dH 0x6c6bff777672ff6c6bff757469ff736b69ff727169ff7066ff6f66ff6766ff6766ff6e6d65ff6c6b65ff6aff696865ff676665)]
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
([w3,w4,w2,w1,w0,w5],dL 0x6005004003002001,dS 0xb0a0d150f0807060504030201,dH 0x700605ff0605ff717005ff6f0504ff6e0504ff6d6c6604ff0201ff0201ff0201ff0201ff6b6703ff6a6703ff696703ff68676603ff650201)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p24_C6x0 : levelOK p24_T p24_K p24_P 5 (p24_D5.map Prod.fst) ((p24_D6.drop (0*64)).take 64) = true := by decide +kernel
theorem p24_I6 : LevelN p24_R p24_T 6 p24_D6 := levelStep p24_B p24_W p24_Q p24_I5 (chunks 64 p24_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p24_C6x0
  ))
theorem p24_L : LowN p24_R p24_T 7 := lowSearch p24_B p24_I6 (by decide +kernel)
def p30_T : Nat := 0xffc08080ffc08080ffc08080ffc08080
def p30_R : List Nat := [0, 1, 2, 3, 4]
def p30_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,16,24),(4,6,22)]
theorem p30_B : baseOK p30_T p30_R p30_E = true := by decide +kernel
theorem p30_S0 : SliceN p30_R p30_T (0xcccccccccccccccccccccccccccccccc,4,[0, 2, 3, 4]) := mkSlice (w:=2) p30_B p6_B p6_L (by decide +kernel)
def p30_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0, 2, 3, 4])]
theorem p30_Y : ∀ s ∈ p30_Z, SliceN p30_R p30_T s := by
  unfold p30_Z
  simp only [List.forall_mem_cons]
  exact ⟨p30_S0,by simp⟩
noncomputable def p30_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p30_P : List (Nat × Nat) := [(20,22),(5,7),(18,22),(3,7),(6,7),(7,14),(6,15),(9,24),(6,22)]
noncomputable def p30_K : List CutV := p30_C.map (mkCut p30_Z)
theorem p30_W : ∀ c ∈ p30_K, CutP p30_R p30_T c := cutsGood p30_Y (by decide +kernel)
theorem p30_Q : p30_P.all (sepOK p30_T) = true := by decide +kernel
def p30_D3 : List StD := []
theorem p30_I3 : LevelN p30_R p30_T 3 p30_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p30_D4 : List StD := [
([w3,w4,w2,w1,w0],dL 0x1,dS 0x90807060504030201,dH 0x1ff01ff01ff01ff01ff01ff6d6c69ff6b6a69ff6867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p30_C4x0 : levelOK p30_T p30_K p30_P 3 (p30_D3.map Prod.fst) ((p30_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p30_I4 : LevelN p30_R p30_T 4 p30_D4 := levelStep p30_B p30_W p30_Q p30_I3 (chunks 64 p30_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p30_C4x0
  ))
theorem p30_L : LowN p30_R p30_T 5 := lowSearch p30_B p30_I4 (by decide +kernel)
def p31_T : Nat := 0xf080c080f080c080f080c080f080c080
def p31_R : List Nat := [0, 1, 2, 3, 4]
def p31_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,12,28)]
theorem p31_B : baseOK p31_T p31_R p31_E = true := by decide +kernel
def p31_Z : List SliceD := []
theorem p31_Y : ∀ s ∈ p31_Z, SliceN p31_R p31_T s := by intro s h; cases h
noncomputable def p31_C : List (Nat × List (Nat × Nat × Nat)) := []
def p31_P : List (Nat × Nat) := [(12,14),(5,7),(10,14),(3,7),(6,7),(21,28),(6,14),(7,22),(6,23),(24,28),(7,21),(5,23),(14,22),(4,28)]
noncomputable def p31_K : List CutV := p31_C.map (mkCut p31_Z)
theorem p31_W : ∀ c ∈ p31_K, CutP p31_R p31_T c := cutsGood p31_Y (by decide +kernel)
theorem p31_Q : p31_P.all (sepOK p31_T) = true := by decide +kernel
def p31_D3 : List StD := []
theorem p31_I3 : LevelN p31_R p31_T 3 p31_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p31_D4 : List StD := [
([w3,w4,w2,w1,w0],dL 0x0,dS 0xe0d0c0b0a090807060504030201,dH 0x72716bff6e67ff6867ff706f65ff6665ff6e67ff6d6c69ff6b6a69ff6867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p31_C4x0 : levelOK p31_T p31_K p31_P 3 (p31_D3.map Prod.fst) ((p31_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p31_I4 : LevelN p31_R p31_T 4 p31_D4 := levelStep p31_B p31_W p31_Q p31_I3 (chunks 64 p31_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p31_C4x0
  ))
theorem p31_L : LowN p31_R p31_T 5 := lowSearch p31_B p31_I4 (by decide +kernel)
def p29_T : Nat := 0xfffff080c080c080fffff080c080c080
def p29_R : List Nat := [0, 1, 2, 3, 4, 5]
def p29_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,32,48),(5,12,44)]
theorem p29_B : baseOK p29_T p29_R p29_E = true := by decide +kernel
theorem p29_S0 : SliceN p29_R p29_T (0x55555555555555555555555555555555,5,[1, 2, 3, 4, 5]) := mkSlice (w:=0) p29_B p30_B p30_L (by decide +kernel)
theorem p29_S1 : SliceN p29_R p29_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4, 5]) := mkSlice (w:=1) p29_B p11_B p11_L (by decide +kernel)
theorem p29_S2 : SliceN p29_R p29_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0, 1, 3, 4, 5]) := mkSlice (w:=4) p29_B p16_B p16_L (by decide +kernel)
theorem p29_S3 : SliceN p29_R p29_T (0xffff0000ffff0000ffff0000ffff,5,[0, 1, 2, 3, 5]) := mkSlice (w:=0) p29_B p31_B p31_L (by decide +kernel)
def p29_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1, 2, 3, 4, 5]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4, 5]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0, 1, 3, 4, 5]),(0xffff0000ffff0000ffff0000ffff,5,[0, 1, 2, 3, 5])]
theorem p29_Y : ∀ s ∈ p29_Z, SliceN p29_R p29_T s := by
  unfold p29_Z
  simp only [List.forall_mem_cons]
  exact ⟨p29_S0,p29_S1,p29_S2,p29_S3,by simp⟩
noncomputable def p29_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2,dC 0x3,dC 0x4]
def p29_P : List (Nat × Nat) := [(12,14),(6,7),(40,44),(3,7),(36,44),(5,7),(6,14),(32,48),(34,50),(21,23),(12,44),(18,50),(37,39),(19,23),(40,56),(22,30),(38,39),(37,44)]
noncomputable def p29_K : List CutV := p29_C.map (mkCut p29_Z)
theorem p29_W : ∀ c ∈ p29_K, CutP p29_R p29_T c := cutsGood p29_Y (by decide +kernel)
theorem p29_Q : p29_P.all (sepOK p29_T) = true := by decide +kernel
def p29_D4 : List StD := []
theorem p29_I4 : LevelN p29_R p29_T 4 p29_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p29_D5 : List StD := [
([w109,w3,w4,w2,w1,w5],dL 0x0,dS 0x120b050703040d011102,dH 0x6c6bff6a69ff6a69ff6867ff6867ff6a69ff6665ff6e6b65ff6a69ff6867ff6dff6c6bff6a69ff6867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p29_C5x0 : levelOK p29_T p29_K p29_P 4 (p29_D4.map Prod.fst) ((p29_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p29_I5 : LevelN p29_R p29_T 5 p29_D5 := levelStep p29_B p29_W p29_Q p29_I4 (chunks 64 p29_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p29_C5x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p29_D6 : List StD := [
([w3,w4,w2,w1,w0,w5],dL 0x4003002001,dS 0x100f0e0d0c0b0a090807060504030201,dH 0x706f6c04ff706f6b69ff74736c69ff686703ff726703ff686703ff71706f65ff6e6d6c65ff6b6a6965ff686703ff0201ff0201ff0201ff0201ff66650201)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p29_C6x0 : levelOK p29_T p29_K p29_P 5 (p29_D5.map Prod.fst) ((p29_D6.drop (0*64)).take 64) = true := by decide +kernel
theorem p29_I6 : LevelN p29_R p29_T 6 p29_D6 := levelStep p29_B p29_W p29_Q p29_I5 (chunks 64 p29_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p29_C6x0
  ))
theorem p29_L : LowN p29_R p29_T 7 := lowSearch p29_B p29_I6 (by decide +kernel)
def p33_T : Nat := 0xfffcf8f8fffcf8f8fffcf8f8fffcf8f8
def p33_R : List Nat := [0, 1, 2, 3, 4]
def p33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,16,24),(4,2,18)]
theorem p33_B : baseOK p33_T p33_R p33_E = true := by decide +kernel
def p33_Z : List SliceD := []
theorem p33_Y : ∀ s ∈ p33_Z, SliceN p33_R p33_T s := by intro s h; cases h
noncomputable def p33_C : List (Nat × List (Nat × Nat × Nat)) := []
def p33_P : List (Nat × Nat) := [(16,18),(1,3),(2,3),(1,4),(0,4),(3,10),(2,11),(9,24),(2,18),(2,4),(3,9),(1,11),(4,8),(0,12),(4,16),(10,18),(0,24)]
noncomputable def p33_K : List CutV := p33_C.map (mkCut p33_Z)
theorem p33_W : ∀ c ∈ p33_K, CutP p33_R p33_T c := cutsGood p33_Y (by decide +kernel)
theorem p33_Q : p33_P.all (sepOK p33_T) = true := by decide +kernel
def p33_D3 : List StD := []
theorem p33_I3 : LevelN p33_R p33_T 3 p33_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p33_D4 : List StD := [
([w3,w4,w2,w1,w0],dL 0x0,dS 0x11100f0e0d0c0b0a090807060504030201,dH 0x75746dff736d69ff727169ff6665ff706f65ff6e6965ff6d6c67ff6b6a67ff696867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p33_C4x0 : levelOK p33_T p33_K p33_P 3 (p33_D3.map Prod.fst) ((p33_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p33_I4 : LevelN p33_R p33_T 4 p33_D4 := levelStep p33_B p33_W p33_Q p33_I3 (chunks 64 p33_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p33_C4x0
  ))
theorem p33_L : LowN p33_R p33_T 5 := lowSearch p33_B p33_I4 (by decide +kernel)
def p34_T : Nat := 0xffecf0e0ffecf0e0ffecf0e0ffecf0e0
def p34_R : List Nat := [0, 1, 2, 3, 4]
def p34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,4,12),(4,2,18)]
theorem p34_B : baseOK p34_T p34_R p34_E = true := by decide +kernel
theorem p34_S0 : SliceN p34_R p34_T (0x33333333333333333333333333333333,4,[0, 2, 3, 4]) := mkSlice (w:=0) p34_B p20_B p20_L (by decide +kernel)
def p34_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0, 2, 3, 4])]
theorem p34_Y : ∀ s ∈ p34_Z, SliceN p34_R p34_T s := by
  unfold p34_Z
  simp only [List.forall_mem_cons]
  exact ⟨p34_S0,by simp⟩
noncomputable def p34_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p34_P : List (Nat × Nat) := [(4,5),(17,18),(4,6),(2,6),(0,5),(17,24),(4,12),(3,18),(2,18),(1,5)]
noncomputable def p34_K : List CutV := p34_C.map (mkCut p34_Z)
theorem p34_W : ∀ c ∈ p34_K, CutP p34_R p34_T c := cutsGood p34_Y (by decide +kernel)
theorem p34_Q : p34_P.all (sepOK p34_T) = true := by decide +kernel
def p34_D3 : List StD := []
theorem p34_I3 : LevelN p34_R p34_T 3 p34_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p34_D4 : List StD := [
([w3,w4,w2,w1,w0],dL 0x1,dS 0xa090807060504030201,dH 0x1ff01ff01ff01ff6701ff6e68ff6d6c65ff6b6a65ff696865ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p34_C4x0 : levelOK p34_T p34_K p34_P 3 (p34_D3.map Prod.fst) ((p34_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p34_I4 : LevelN p34_R p34_T 4 p34_D4 := levelStep p34_B p34_W p34_Q p34_I3 (chunks 64 p34_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p34_C4x0
  ))
theorem p34_L : LowN p34_R p34_T 5 := lowSearch p34_B p34_I4 (by decide +kernel)
def p35_T : Nat := 0xffecfcecffecfcecffecfcecffecfcec
def p35_R : List Nat := [0, 1, 2, 3, 4]
def p35_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,8,24)]
theorem p35_B : baseOK p35_T p35_R p35_E = true := by decide +kernel
def p35_Z : List SliceD := []
theorem p35_Y : ∀ s ∈ p35_Z, SliceN p35_R p35_T s := by intro s h; cases h
noncomputable def p35_C : List (Nat × List (Nat × Nat × Nat)) := []
def p35_P : List (Nat × Nat) := [(0,2),(1,2),(0,3),(8,12),(1,5),(4,5),(17,24),(4,12),(5,20),(4,21),(2,4),(2,8),(2,16),(0,18),(5,17),(1,21),(12,20),(0,24)]
noncomputable def p35_K : List CutV := p35_C.map (mkCut p35_Z)
theorem p35_W : ∀ c ∈ p35_K, CutP p35_R p35_T c := cutsGood p35_Y (by decide +kernel)
theorem p35_Q : p35_P.all (sepOK p35_T) = true := by decide +kernel
def p35_D3 : List StD := []
theorem p35_I3 : LevelN p35_R p35_T 3 p35_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p35_D4 : List StD := [
([w3,w4,w2,w1,w0],dL 0x0,dS 0x1211100f0e0d0c0b0a090807060504030201,dH 0x76756cff747368ff6968ff727165ff706c65ff6f6865ff6e6d6aff6c6b6aff6968ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p35_C4x0 : levelOK p35_T p35_K p35_P 3 (p35_D3.map Prod.fst) ((p35_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p35_I4 : LevelN p35_R p35_T 4 p35_D4 := levelStep p35_B p35_W p35_Q p35_I3 (chunks 64 p35_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p35_C4x0
  ))
theorem p35_L : LowN p35_R p35_T 5 := lowSearch p35_B p35_I4 (by decide +kernel)
def p32_T : Nat := 0xfffffaf0ffc0fac0fffffaf0ffc0fac0
def p32_R : List Nat := [0, 1, 2, 3, 4, 5]
def p32_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,8,24),(5,4,36)]
theorem p32_B : baseOK p32_T p32_R p32_E = true := by decide +kernel
theorem p32_S0 : SliceN p32_R p32_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4, 5]) := mkSlice (w:=1) p32_B p33_B p33_L (by decide +kernel)
theorem p32_S1 : SliceN p32_R p32_T (0x55555555555555555555555555555555,5,[1, 2, 3, 4, 5]) := mkSlice (w:=0) p32_B p5_B p5_L (by decide +kernel)
theorem p32_S2 : SliceN p32_R p32_T (0x33333333333333333333333333333333,5,[0, 2, 3, 4, 5]) := mkSlice (w:=0) p32_B p34_B p34_L (by decide +kernel)
theorem p32_S3 : SliceN p32_R p32_T (0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4, 5]) := mkSlice (w:=2) p32_B p35_B p35_L (by decide +kernel)
theorem p32_S4 : SliceN p32_R p32_T (0x3030303030303030303030303030303,4,[0, 3, 4, 5]) := mkSlice (w:=0) p32_B p20_B p20_L (by decide +kernel)
theorem p32_S5 : SliceN p32_R p32_T (0x550055005500550055005500550055,4,[1, 2, 4, 5]) := mkSlice (w:=0) p32_B p6_B p6_L (by decide +kernel)
def p32_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4, 5]),(0x55555555555555555555555555555555,5,[1, 2, 3, 4, 5]),(0x33333333333333333333333333333333,5,[0, 2, 3, 4, 5]),(0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4, 5]),(0x3030303030303030303030303030303,4,[0, 3, 4, 5]),(0x550055005500550055005500550055,4,[1, 2, 4, 5])]
theorem p32_Y : ∀ s ∈ p32_Z, SliceN p32_R p32_T s := by
  unfold p32_Z
  simp only [List.forall_mem_cons]
  exact ⟨p32_S0,p32_S1,p32_S2,p32_S3,p32_S4,p32_S5,by simp⟩
noncomputable def p32_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2,dC 0x3,dC 0x4,dC 0x5,dC 0x6]
def p32_P : List (Nat × Nat) := [(4,6),(8,9),(5,7),(10,11),(2,6),(3,7),(8,12),(1,9),(4,12),(8,24),(18,22),(32,36),(32,48),(16,24),(4,36),(33,41),(16,48)]
noncomputable def p32_K : List CutV := p32_C.map (mkCut p32_Z)
theorem p32_W : ∀ c ∈ p32_K, CutP p32_R p32_T c := cutsGood p32_Y (by decide +kernel)
theorem p32_Q : p32_P.all (sepOK p32_T) = true := by decide +kernel
def p32_D5 : List StD := []
theorem p32_I5 : LevelN p32_R p32_T 5 p32_D5 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p32_D6 : List StD := [
([w3,w4,w2,w1,w0,w5],dL 0x6005004003002001,dS 0x11100f0e0d0c0b0a090807060504030201,dH 0x7573716eff74736c06ff72716e6cff706905ff6f6e6905ff6d6c6b69ff0403ff0403ff0403ff6b650403ff0201ff0201ff0201ff6a69660201ff68676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p32_C6x0 : levelOK p32_T p32_K p32_P 5 (p32_D5.map Prod.fst) ((p32_D6.drop (0*64)).take 64) = true := by decide +kernel
theorem p32_I6 : LevelN p32_R p32_T 6 p32_D6 := levelStep p32_B p32_W p32_Q p32_I5 (chunks 64 p32_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p32_C6x0
  ))
theorem p32_L : LowN p32_R p32_T 7 := lowSearch p32_B p32_I6 (by decide +kernel)
def p37_T : Nat := 0xec00e000ec00e000ec00e000ec00e000
def p37_R : List Nat := [0, 1, 2, 3, 4]
def p37_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,10,26)]
theorem p37_B : baseOK p37_T p37_R p37_E = true := by decide +kernel
def p37_Z : List SliceD := []
theorem p37_Y : ∀ s ∈ p37_Z, SliceN p37_R p37_T s := by intro s h; cases h
noncomputable def p37_C : List (Nat × List (Nat × Nat × Nat)) := []
def p37_P : List (Nat × Nat) := [(12,13),(25,26),(12,14),(10,14),(8,13),(6,14),(4,13),(11,26),(10,26),(9,13),(5,13),(8,26),(18,26),(13,25)]
noncomputable def p37_K : List CutV := p37_C.map (mkCut p37_Z)
theorem p37_W : ∀ c ∈ p37_K, CutP p37_R p37_T c := cutsGood p37_Y (by decide +kernel)
theorem p37_Q : p37_P.all (sepOK p37_T) = true := by decide +kernel
def p37_D3 : List StD := []
theorem p37_I3 : LevelN p37_R p37_T 3 p37_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p37_D4 : List StD := [
([w3,w4,w2,w1,w0],dL 0x0,dS 0xe0d0c0b0a090807060504030201,dH 0x716aff726d68ff716aff706d67ff6f6aff6e68ff6d6c65ff6b6a65ff696865ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p37_C4x0 : levelOK p37_T p37_K p37_P 3 (p37_D3.map Prod.fst) ((p37_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p37_I4 : LevelN p37_R p37_T 4 p37_D4 := levelStep p37_B p37_W p37_Q p37_I3 (chunks 64 p37_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p37_C4x0
  ))
theorem p37_L : LowN p37_R p37_T 5 := lowSearch p37_B p37_I4 (by decide +kernel)
def p36_T : Nat := 0xffffec00f000e000ffffec00f000e000
def p36_R : List Nat := [0, 1, 2, 3, 4, 5]
def p36_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,12,28),(5,10,42)]
theorem p36_B : baseOK p36_T p36_R p36_E = true := by decide +kernel
theorem p36_S0 : SliceN p36_R p36_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4, 5]) := mkSlice (w:=1) p36_B p9_B p9_L (by decide +kernel)
theorem p36_S1 : SliceN p36_R p36_T (0x55555555555555555555555555555555,5,[1, 2, 3, 4, 5]) := mkSlice (w:=0) p36_B p3_B p3_L (by decide +kernel)
theorem p36_S2 : SliceN p36_R p36_T (0x33333333333333333333333333333333,5,[0, 2, 3, 4, 5]) := mkSlice (w:=0) p36_B p19_B p19_L (by decide +kernel)
theorem p36_S3 : SliceN p36_R p36_T (0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0, 1, 2, 4, 5]) := mkSlice (w:=8) p36_B p34_B p34_L (by decide +kernel)
theorem p36_S4 : SliceN p36_R p36_T (0xffff0000ffff0000ffff0000ffff,5,[0, 1, 2, 3, 5]) := mkSlice (w:=0) p36_B p37_B p37_L (by decide +kernel)
def p36_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4, 5]),(0x55555555555555555555555555555555,5,[1, 2, 3, 4, 5]),(0x33333333333333333333333333333333,5,[0, 2, 3, 4, 5]),(0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0, 1, 2, 4, 5]),(0xffff0000ffff0000ffff0000ffff,5,[0, 1, 2, 3, 5])]
theorem p36_Y : ∀ s ∈ p36_Z, SliceN p36_R p36_T s := by
  unfold p36_Z
  simp only [List.forall_mem_cons]
  exact ⟨p36_S0,p36_S1,p36_S2,p36_S3,p36_S4,by simp⟩
noncomputable def p36_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2,dC 0x3,dC 0x4,dC 0x5]
def p36_P : List (Nat × Nat) := [(12,14),(12,13),(41,43),(9,13),(10,14),(5,13),(4,14),(34,48),(34,42),(12,28),(32,48),(10,42),(20,52),(41,45)]
noncomputable def p36_K : List CutV := p36_C.map (mkCut p36_Z)
theorem p36_W : ∀ c ∈ p36_K, CutP p36_R p36_T c := cutsGood p36_Y (by decide +kernel)
theorem p36_Q : p36_P.all (sepOK p36_T) = true := by decide +kernel
def p36_D5 : List StD := []
theorem p36_I5 : LevelN p36_R p36_T 5 p36_D5 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p36_D6 : List StD := [
([w3,w4,w2,w1,w0,w5],dL 0x5004003002001,dS 0xe0d0c0b0a090807060504030201,dH 0x6f6e05ff6d6a04ff6f0504ff72717068ff6f6e05ff6d6a04ff676503ff6c0503ff6b6a650403ff69686765ff0201ff0201ff0201ff0201ff6766650201)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p36_C6x0 : levelOK p36_T p36_K p36_P 5 (p36_D5.map Prod.fst) ((p36_D6.drop (0*64)).take 64) = true := by decide +kernel
theorem p36_I6 : LevelN p36_R p36_T 6 p36_D6 := levelStep p36_B p36_W p36_Q p36_I5 (chunks 64 p36_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p36_C6x0
  ))
theorem p36_L : LowN p36_R p36_T 7 := lowSearch p36_B p36_I6 (by decide +kernel)
def p39_T : Nat := 0xfac0fac0fac0fac0fac0fac0fac0fac0
def p39_R : List Nat := [0, 1, 2, 3]
def p39_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem p39_B : baseOK p39_T p39_R p39_E = true := by decide +kernel
def p39_Z : List SliceD := []
theorem p39_Y : ∀ s ∈ p39_Z, SliceN p39_R p39_T s := by intro s h; cases h
noncomputable def p39_C : List (Nat × List (Nat × Nat × Nat)) := []
def p39_P : List (Nat × Nat) := [(4,6),(5,6),(4,7),(2,6),(3,6),(2,7),(4,12),(1,9),(8,12),(3,9)]
noncomputable def p39_K : List CutV := p39_C.map (mkCut p39_Z)
theorem p39_W : ∀ c ∈ p39_K, CutP p39_R p39_T c := cutsGood p39_Y (by decide +kernel)
theorem p39_Q : p39_P.all (sepOK p39_T) = true := by decide +kernel
def p39_D2 : List StD := []
theorem p39_I2 : LevelN p39_R p39_T 2 p39_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p39_D3 : List StD := [
([w3,w4,w2,w1],dL 0x0,dS 0xa090807060504030201,dH 0x6d68ff6e6b65ff6d68ff6c6bff6a6968ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p39_C3x0 : levelOK p39_T p39_K p39_P 2 (p39_D2.map Prod.fst) ((p39_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p39_I3 : LevelN p39_R p39_T 3 p39_D3 := levelStep p39_B p39_W p39_Q p39_I2 (chunks 64 p39_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p39_C3x0
  ))
theorem p39_L : LowN p39_R p39_T 4 := lowSearch p39_B p39_I3 (by decide +kernel)
def p40_T : Nat := 0xf8a8f8a8f8a8f8a8f8a8f8a8f8a8f8a8
def p40_R : List Nat := [0, 1, 2, 3]
def p40_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12)]
theorem p40_B : baseOK p40_T p40_R p40_E = true := by decide +kernel
def p40_Z : List SliceD := []
theorem p40_Y : ∀ s ∈ p40_Z, SliceN p40_R p40_T s := by intro s h; cases h
noncomputable def p40_C : List (Nat × List (Nat × Nat × Nat)) := []
def p40_P : List (Nat × Nat) := [(4,5),(1,3),(0,3),(2,3),(3,10),(2,11),(10,12),(1,5),(3,9),(1,11),(5,9),(0,12)]
noncomputable def p40_K : List CutV := p40_C.map (mkCut p40_Z)
theorem p40_W : ∀ c ∈ p40_K, CutP p40_R p40_T c := cutsGood p40_Y (by decide +kernel)
theorem p40_Q : p40_P.all (sepOK p40_T) = true := by decide +kernel
def p40_D2 : List StD := []
theorem p40_I2 : LevelN p40_R p40_T 2 p40_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p40_D3 : List StD := [
([w3,w4,w2,w1],dL 0x0,dS 0xc0b0a090807060504030201,dH 0x706f6cff6e6d66ff6c6b66ff6a6965ff6865ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p40_C3x0 : levelOK p40_T p40_K p40_P 2 (p40_D2.map Prod.fst) ((p40_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p40_I3 : LevelN p40_R p40_T 3 p40_D3 := levelStep p40_B p40_W p40_Q p40_I2 (chunks 64 p40_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p40_C3x0
  ))
theorem p40_L : LowN p40_R p40_T 4 := lowSearch p40_B p40_I3 (by decide +kernel)
def p41_T : Nat := 0xeca8eca8eca8eca8eca8eca8eca8eca8
def p41_R : List Nat := [0, 1, 2, 3]
def p41_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10)]
theorem p41_B : baseOK p41_T p41_R p41_E = true := by decide +kernel
def p41_Z : List SliceD := []
theorem p41_Y : ∀ s ∈ p41_Z, SliceN p41_R p41_T s := by intro s h; cases h
noncomputable def p41_C : List (Nat × List (Nat × Nat × Nat)) := []
def p41_P : List (Nat × Nat) := [(4,5),(1,3),(0,3),(2,3),(5,12),(2,10),(10,12),(1,5),(0,10),(5,9)]
noncomputable def p41_K : List CutV := p41_C.map (mkCut p41_Z)
theorem p41_W : ∀ c ∈ p41_K, CutP p41_R p41_T c := cutsGood p41_Y (by decide +kernel)
theorem p41_Q : p41_P.all (sepOK p41_T) = true := by decide +kernel
def p41_D2 : List StD := []
theorem p41_I2 : LevelN p41_R p41_T 2 p41_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p41_D3 : List StD := [
([w3,w4,w2,w1],dL 0x0,dS 0xa090807060504030201,dH 0x6e6c6aff6d6a66ff6c6b66ff6a6965ff6865ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p41_C3x0 : levelOK p41_T p41_K p41_P 2 (p41_D2.map Prod.fst) ((p41_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p41_I3 : LevelN p41_R p41_T 3 p41_D3 := levelStep p41_B p41_W p41_Q p41_I2 (chunks 64 p41_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p41_C3x0
  ))
theorem p41_L : LowN p41_R p41_T 4 := lowSearch p41_B p41_I3 (by decide +kernel)
def p38_T : Nat := 0xfac08880fac08880fac08880fac08880
def p38_R : List Nat := [0, 1, 2, 3, 4]
def p38_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,6,22)]
theorem p38_B : baseOK p38_T p38_R p38_E = true := by decide +kernel
theorem p38_S0 : SliceN p38_R p38_T (0xffff0000ffff0000ffff0000ffff0000,4,[0, 1, 2, 3]) := mkSlice (w:=16) p38_B p39_B p39_L (by decide +kernel)
theorem p38_S1 : SliceN p38_R p38_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1, 2, 3, 4]) := mkSlice (w:=1) p38_B p40_B p40_L (by decide +kernel)
theorem p38_S2 : SliceN p38_R p38_T (0xcccccccccccccccccccccccccccccccc,4,[0, 2, 3, 4]) := mkSlice (w:=2) p38_B p41_B p41_L (by decide +kernel)
theorem p38_S3 : SliceN p38_R p38_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0, 1, 3, 4]) := mkSlice (w:=4) p38_B p6_B p6_L (by decide +kernel)
theorem p38_S4 : SliceN p38_R p38_T (0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0, 1, 2, 4]) := mkSlice (w:=8) p38_B p27_B p27_L (by decide +kernel)
def p38_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,4,[0, 1, 2, 3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1, 2, 3, 4]),(0xcccccccccccccccccccccccccccccccc,4,[0, 2, 3, 4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0, 1, 3, 4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0, 1, 2, 4])]
theorem p38_Y : ∀ s ∈ p38_Z, SliceN p38_R p38_T s := by
  unfold p38_Z
  simp only [List.forall_mem_cons]
  exact ⟨p38_S0,p38_S1,p38_S2,p38_S3,p38_S4,by simp⟩
noncomputable def p38_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2,dC 0x3,dC 0x4,dC 0x5]
def p38_P : List (Nat × Nat) := [(6,7),(5,7),(18,22),(3,7),(17,25),(3,11),(6,22),(9,25),(20,22),(2,11),(9,11),(21,25),(21,22),(24,25),(20,28),(24,28),(21,29),(13,29),(11,14),(7,14),(21,23),(19,23),(11,26),(11,13),(10,11),(26,30),(14,30),(7,13),(26,27),(19,27),(7,21),(14,15),(13,15),(7,19),(11,19)]
noncomputable def p38_K : List CutV := p38_C.map (mkCut p38_Z)
theorem p38_W : ∀ c ∈ p38_K, CutP p38_R p38_T c := cutsGood p38_Y (by decide +kernel)
theorem p38_Q : p38_P.all (sepOK p38_T) = true := by decide +kernel
def p38_D3 : List StD := []
theorem p38_I3 : LevelN p38_R p38_T 3 p38_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p38_D4 : List StD := [
([w67,w3,w4,w2,w1],dL 0x0,dS 0xc0b0a0504030209070801,dH 0x6f6c6aff6e68ff6e68ff6d6c65ff6b6a65ff696865ff6766ff6766ff6766ff676665),
([w68,w3,w4,w1,w0],dL 0x0,dS 0x5060e010910020b0403,dH 0x6e6dff6a67ff6867ff6c6bff6c6bff6a67ff6665ff6965ff686765ff6665),
([w69,w3,w4,w2,w0],dL 0x0,dS 0x409050610030b020e01,dH 0x6e69ff6d67ff6867ff6665ff6665ff6665ff6c6bff6a69ff6867ff6665),
([w70,w4,w2,w1,w0],dL 0x0,dS 0x506100b0e0104030209,dH 0x6e6dff6867ff6c67ff6665ff6b65ff6b65ff6a69ff6a69ff6867ff6665),
([w71,w3,w2,w1,w0],dL 0x0,dS 0x506100e0104030b0209,dH 0x6e6dff6968ff6c68ff6b6aff6b6aff6968ff6665ff6765ff6765ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p38_C4x0 : levelOK p38_T p38_K p38_P 3 (p38_D3.map Prod.fst) ((p38_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p38_I4 : LevelN p38_R p38_T 4 p38_D4 := levelStep p38_B p38_W p38_Q p38_I3 (chunks 64 p38_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p38_C4x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p38_D5 : List StD := [
([w14,w3,w4,w2,w1,w0],dL 0x1,dS 0x10080f0e090d07060504030201,dH 0x6a69ff6867ff7167ff706bff6a69ff7167ff706e6bff6f69ff6867ff6e6d6cff6b01ff6a69ff6867ff66ff65),
([w46,w3,w4,w2,w1,w0],dL 0x0,dS 0x80b0f0e03131207110504020901,dH 0x6c6bff726bff6a69ff6766ff7166ff7166ff6c6bff7069ff6f6e6dff6766ff6c6bff6a69ff68ff6766ff65),
([w15,w3,w4,w2,w1,w0],dL 0x4,dS 0x10010f140409080705030b020e,dH 0x6b6aff6b6aff716f68ff6c66ff6766ff6766ff6b6aff706f6eff6d68ff6c66ff6b6aff69ff6801ff6766ff65),
([w24,w3,w4,w2,w1,w0],dL 0x0,dS 0x4100b07170a0109080506160315020e,dH 0x6b6aff7468ff7368ff6766ff7266ff7266ff71706eff6f6e6aff6968ff6d66ff6cff6b6aff6968ff6766ff65),
([w3,w16,w4,w2,w1,w0],dL 0x5,dS 0xf060b10180708050302010e,dH 0x6b6aff6b6aff706d69ff6b6aff6f6e69ff6e6d6cff6b6aff6901ff68ff67ff6665ff6665ff6665ff6665ff6665),
([w3,w47,w4,w2,w1,w0],dL 0x0,dS 0x4051c101b07061a030b0e02091901,dH 0x6f6eff736bff6c6bff6867ff727167ff706bff6f6eff6dff6c6bff6aff6965ff6665ff6665ff686765ff6665),
([w3,w25,w4,w2,w1,w0],dL 0x0,dS 0x610081f020b071e050304090e1d01,dH 0x736bff6a69ff7269ff71706eff6c6bff6f6e69ff6dff6c6bff6a69ff68ff6665ff6665ff6665ff6765ff6665),
([w3,w4,w62,w2,w1,w0],dL 0x0,dS 0x50c12070f100b210e040320010209,dH 0x7170ff6a69ff737269ff7170ff6fff6eff6665ff6c65ff6d65ff6c65ff6b67ff6867ff6a6967ff6867ff6665),
([w3,w4,w7,w2,w1,w0],dL 0x2,dS 0x6040822070f05030b0e010209,dH 0x716bff706f6eff6c6bff6dff6c6bff6aff6665ff6965ff6965ff6665ff6867ff6867ff6867ff6701ff6665),
([w3,w4,w2,w8,w1,w0],dL 0x3,dS 0x607230805100b0e0104030209,dH 0x71706fff6eff6dff6867ff6c67ff6c67ff6665ff6b65ff6501ff6b65ff6a69ff6a69ff6a69ff6867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p38_C5x0 : levelOK p38_T p38_K p38_P 4 (p38_D4.map Prod.fst) ((p38_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p38_I5 : LevelN p38_R p38_T 5 p38_D5 := levelStep p38_B p38_W p38_Q p38_I4 (chunks 64 p38_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p38_C5x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p38_D6 : List StD := [
([w3,w4,w2,w1,w0],dL 0x1005004003002,dS 0x60405080b10070f03010e09,dH 0x706a690504ff6f6d680503ff6e69680403ff6d6c650502ff6c69650402ff6c6b650302ff6a67660501ff6967660401ff6867660301ff6766650201)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p38_C6x0 : levelOK p38_T p38_K p38_P 5 (p38_D5.map Prod.fst) ((p38_D6.drop (0*64)).take 64) = true := by decide +kernel
theorem p38_I6 : LevelN p38_R p38_T 6 p38_D6 := levelStep p38_B p38_W p38_Q p38_I5 (chunks 64 p38_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p38_C6x0
  ))
theorem p38_L : LowN p38_R p38_T 7 := lowSearch p38_B p38_I6 (by decide +kernel)
def p43_T : Nat := 0xfca8eca8fca8eca8fca8eca8fca8eca8
def p43_R : List Nat := [0, 1, 2, 3, 4]
def p43_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,12,28)]
theorem p43_B : baseOK p43_T p43_R p43_E = true := by decide +kernel
def p43_Z : List SliceD := []
theorem p43_Y : ∀ s ∈ p43_Z, SliceN p43_R p43_T s := by intro s h; cases h
noncomputable def p43_C : List (Nat × List (Nat × Nat × Nat)) := []
def p43_P : List (Nat × Nat) := [(4,5),(1,3),(0,3),(2,3),(5,12),(2,10),(3,18),(2,19),(10,12),(1,5),(0,10),(3,17),(1,19),(5,9),(5,17),(1,21),(10,18),(2,26)]
noncomputable def p43_K : List CutV := p43_C.map (mkCut p43_Z)
theorem p43_W : ∀ c ∈ p43_K, CutP p43_R p43_T c := cutsGood p43_Y (by decide +kernel)
theorem p43_Q : p43_P.all (sepOK p43_T) = true := by decide +kernel
def p43_D3 : List StD := []
theorem p43_I3 : LevelN p43_R p43_T 3 p43_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p43_D4 : List StD := [
([w3,w4,w2,w1,w0],dL 0x0,dS 0x1211100f0e0d0c0b0a090807060504030201,dH 0x76756aff74736eff726e6aff717066ff6f6a66ff6e6d66ff6c6b65ff6a6965ff6865ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p43_C4x0 : levelOK p43_T p43_K p43_P 3 (p43_D3.map Prod.fst) ((p43_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p43_I4 : LevelN p43_R p43_T 4 p43_D4 := levelStep p43_B p43_W p43_Q p43_I3 (chunks 64 p43_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p43_C4x0
  ))
theorem p43_L : LowN p43_R p43_T 5 := lowSearch p43_B p43_I4 (by decide +kernel)
def p44_T : Nat := 0xffffeca8ffffeca8ffffeca8ffffeca8
def p44_R : List Nat := [0, 1, 2, 3, 4]
def p44_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,0,16)]
theorem p44_B : baseOK p44_T p44_R p44_E = true := by decide +kernel
def p44_Z : List SliceD := []
theorem p44_Y : ∀ s ∈ p44_Z, SliceN p44_R p44_T s := by intro s h; cases h
noncomputable def p44_C : List (Nat × List (Nat × Nat × Nat)) := []
def p44_P : List (Nat × Nat) := [(4,5),(1,3),(0,3),(2,3),(5,12),(2,10),(1,16),(0,16),(10,12),(1,5),(0,10),(2,16),(5,9),(4,16),(8,16)]
noncomputable def p44_K : List CutV := p44_C.map (mkCut p44_Z)
theorem p44_W : ∀ c ∈ p44_K, CutP p44_R p44_T c := cutsGood p44_Y (by decide +kernel)
theorem p44_Q : p44_P.all (sepOK p44_T) = true := by decide +kernel
def p44_D3 : List StD := []
theorem p44_I3 : LevelN p44_R p44_T 3 p44_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p44_D4 : List StD := [
([w3,w4,w2,w1,w0],dL 0x0,dS 0xf0e0d0c0b0a090807060504030201,dH 0x736c6aff726e6cff716e6aff706c66ff6f6a66ff6e6d66ff6c6b65ff6a6965ff6865ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p44_C4x0 : levelOK p44_T p44_K p44_P 3 (p44_D3.map Prod.fst) ((p44_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p44_I4 : LevelN p44_R p44_T 4 p44_D4 := levelStep p44_B p44_W p44_Q p44_I3 (chunks 64 p44_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p44_C4x0
  ))
theorem p44_L : LowN p44_R p44_T 5 := lowSearch p44_B p44_I4 (by decide +kernel)
def p42_T : Nat := 0xffffeca8fca8eca8ffffeca8fca8eca8
def p42_R : List Nat := [0, 1, 2, 3, 4, 5]
def p42_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,12,28),(5,16,48)]
theorem p42_B : baseOK p42_T p42_R p42_E = true := by decide +kernel
theorem p42_S0 : SliceN p42_R p42_T (0x55555555555555555555555555555555,5,[1, 2, 3, 4, 5]) := mkSlice (w:=0) p42_B p4_B p4_L (by decide +kernel)
theorem p42_S1 : SliceN p42_R p42_T (0x33333333333333333333333333333333,5,[0, 2, 3, 4, 5]) := mkSlice (w:=0) p42_B p21_B p21_L (by decide +kernel)
theorem p42_S2 : SliceN p42_R p42_T (0xffffffff00000000ffffffff,5,[0, 1, 2, 3, 4]) := mkSlice (w:=0) p42_B p43_B p43_L (by decide +kernel)
theorem p42_S3 : SliceN p42_R p42_T (0xffffffff00000000ffffffff00000000,5,[0, 1, 2, 3, 4]) := mkSlice (w:=32) p42_B p44_B p44_L (by decide +kernel)
def p42_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1, 2, 3, 4, 5]),(0x33333333333333333333333333333333,5,[0, 2, 3, 4, 5]),(0xffffffff00000000ffffffff,5,[0, 1, 2, 3, 4]),(0xffffffff00000000ffffffff00000000,5,[0, 1, 2, 3, 4])]
theorem p42_Y : ∀ s ∈ p42_Z, SliceN p42_R p42_T s := by
  unfold p42_Z
  simp only [List.forall_mem_cons]
  exact ⟨p42_S0,p42_S1,p42_S2,p42_S3,by simp⟩
noncomputable def p42_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2,dC 0x3,dC 0x4]
def p42_P : List (Nat × Nat) := [(8,10),(4,5),(1,3),(2,3),(24,28),(1,5),(2,10),(12,13),(18,19),(34,35),(12,14),(17,19),(33,35),(6,14),(32,48),(12,28),(16,48),(20,52),(33,37),(18,26),(24,56),(34,42)]
noncomputable def p42_K : List CutV := p42_C.map (mkCut p42_Z)
theorem p42_W : ∀ c ∈ p42_K, CutP p42_R p42_T c := cutsGood p42_Y (by decide +kernel)
theorem p42_Q : p42_P.all (sepOK p42_T) = true := by decide +kernel
def p42_D5 : List StD := []
theorem p42_I5 : LevelN p42_R p42_T 5 p42_D5 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p42_D6 : List StD := [
([w3,w4,w2,w1,w0,w5],dL 0x4003002001,dS 0x161514131211100f0e0d0c0b0a090807060504030201,dH 0x750403ff7a79756bff7874736bff77767569ff74736a69ff726b6a69ff716502ff706502ff676502ff6f696502ff6e6601ff6d6601ff6c6b6601ff6a696866ff68676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p42_C6x0 : levelOK p42_T p42_K p42_P 5 (p42_D5.map Prod.fst) ((p42_D6.drop (0*64)).take 64) = true := by decide +kernel
theorem p42_I6 : LevelN p42_R p42_T 6 p42_D6 := levelStep p42_B p42_W p42_Q p42_I5 (chunks 64 p42_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p42_C6x0
  ))
theorem p42_L : LowN p42_R p42_T 7 := lowSearch p42_B p42_I6 (by decide +kernel)
def p45_T : Nat := 0xfaf08880fac08880faf08880fac08880
def p45_R : List Nat := [0, 1, 2, 3, 4, 5]
def p45_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,6,22),(5,20,52)]
theorem p45_B : baseOK p45_T p45_R p45_E = true := by decide +kernel
theorem p45_S0 : SliceN p45_R p45_T (0x33333333333333333333333333333333,5,[0, 2, 3, 4, 5]) := mkSlice (w:=0) p45_B p37_B p37_L (by decide +kernel)
theorem p45_S1 : SliceN p45_R p45_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4, 5]) := mkSlice (w:=1) p45_B p12_B p12_L (by decide +kernel)
theorem p45_S2 : SliceN p45_R p45_T (0xffffffff00000000ffffffff,7,[0, 1, 2, 3, 4]) := mkSlice (w:=0) p45_B p38_B p38_L (by decide +kernel)
def p45_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0, 2, 3, 4, 5]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4, 5]),(0xffffffff00000000ffffffff,7,[0, 1, 2, 3, 4])]
theorem p45_Y : ∀ s ∈ p45_Z, SliceN p45_R p45_T s := by
  unfold p45_Z
  simp only [List.forall_mem_cons]
  exact ⟨p45_S0,p45_S1,p45_S2,by simp⟩
noncomputable def p45_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2,dC 0x3]
def p45_P : List (Nat × Nat) := [(20,22),(6,7)]
noncomputable def p45_K : List CutV := p45_C.map (mkCut p45_Z)
theorem p45_W : ∀ c ∈ p45_K, CutP p45_R p45_T c := cutsGood p45_Y (by decide +kernel)
theorem p45_Q : p45_P.all (sepOK p45_T) = true := by decide +kernel
def p45_D6 : List StD := []
theorem p45_I6 : LevelN p45_R p45_T 6 p45_D6 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p45_D7 : List StD := [
([w3,w4,w2,w1,w0,w5],dL 0x3002001,dS 0x201,dH 0x3ff03ff03ff03ff03ff03ff03ff03ff03ff03ff03ff03ff03ff03ff6665030201)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p45_C7x0 : levelOK p45_T p45_K p45_P 6 (p45_D6.map Prod.fst) ((p45_D7.drop (0*64)).take 64) = true := by decide +kernel
theorem p45_I7 : LevelN p45_R p45_T 7 p45_D7 := levelStep p45_B p45_W p45_Q p45_I6 (chunks 64 p45_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p45_C7x0
  ))
theorem p45_L : LowN p45_R p45_T 8 := lowSearch p45_B p45_I7 (by decide +kernel)
def p46_T : Nat := 0xece0ece0ece0ece0ece0ece0ece0ece0
def p46_R : List Nat := [0, 1, 2, 3]
def p46_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
theorem p46_B : baseOK p46_T p46_R p46_E = true := by decide +kernel
def p46_Z : List SliceD := []
theorem p46_Y : ∀ s ∈ p46_Z, SliceN p46_R p46_T s := by intro s h; cases h
noncomputable def p46_C : List (Nat × List (Nat × Nat × Nat)) := []
def p46_P : List (Nat × Nat) := [(4,5),(9,10),(4,6),(2,6),(0,5),(3,10),(2,10),(1,5),(0,10),(5,9)]
noncomputable def p46_K : List CutV := p46_C.map (mkCut p46_Z)
theorem p46_W : ∀ c ∈ p46_K, CutP p46_R p46_T c := cutsGood p46_Y (by decide +kernel)
theorem p46_Q : p46_P.all (sepOK p46_T) = true := by decide +kernel
def p46_D2 : List StD := []
theorem p46_I2 : LevelN p46_R p46_T 2 p46_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p46_D3 : List StD := [
([w3,w4,w2,w1],dL 0x0,dS 0xa090807060504030201,dH 0x6e6b68ff6d6b67ff6c68ff6b6a65ff696865ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p46_C3x0 : levelOK p46_T p46_K p46_P 2 (p46_D2.map Prod.fst) ((p46_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p46_I3 : LevelN p46_R p46_T 3 p46_D3 := levelStep p46_B p46_W p46_Q p46_I2 (chunks 64 p46_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p46_C3x0
  ))
theorem p46_L : LowN p46_R p46_T 4 := lowSearch p46_B p46_I3 (by decide +kernel)
def p47_T : Nat := 0xffc08880fac08880ffc08880fac08880
def p47_R : List Nat := [0, 1, 2, 3, 4, 5]
def p47_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,6,22),(5,24,56)]
theorem p47_B : baseOK p47_T p47_R p47_E = true := by decide +kernel
theorem p47_S0 : SliceN p47_R p47_T (0x55555555555555555555555555555555,5,[1, 2, 3, 4, 5]) := mkSlice (w:=0) p47_B p7_B p7_L (by decide +kernel)
theorem p47_S1 : SliceN p47_R p47_T (0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4, 5]) := mkSlice (w:=2) p47_B p43_B p43_L (by decide +kernel)
theorem p47_S2 : SliceN p47_R p47_T (0xffffffff00000000ffffffff,7,[0, 1, 2, 3, 4]) := mkSlice (w:=0) p47_B p38_B p38_L (by decide +kernel)
def p47_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1, 2, 3, 4, 5]),(0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4, 5]),(0xffffffff00000000ffffffff,7,[0, 1, 2, 3, 4])]
theorem p47_Y : ∀ s ∈ p47_Z, SliceN p47_R p47_T s := by
  unfold p47_Z
  simp only [List.forall_mem_cons]
  exact ⟨p47_S0,p47_S1,p47_S2,by simp⟩
noncomputable def p47_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2,dC 0x3]
def p47_P : List (Nat × Nat) := [(24,25),(5,7),(4,7)]
noncomputable def p47_K : List CutV := p47_C.map (mkCut p47_Z)
theorem p47_W : ∀ c ∈ p47_K, CutP p47_R p47_T c := cutsGood p47_Y (by decide +kernel)
theorem p47_Q : p47_P.all (sepOK p47_T) = true := by decide +kernel
def p47_D6 : List StD := []
theorem p47_I6 : LevelN p47_R p47_T 6 p47_D6 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p47_D7 : List StD := [
([w3,w4,w2,w1,w0,w5],dL 0x3002001,dS 0x30201,dH 0x3ff03ff03ff03ff03ff03ff03ff03ff03ff03ff03ff03ff03ff03ff676665030201)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p47_C7x0 : levelOK p47_T p47_K p47_P 6 (p47_D6.map Prod.fst) ((p47_D7.drop (0*64)).take 64) = true := by decide +kernel
theorem p47_I7 : LevelN p47_R p47_T 7 p47_D7 := levelStep p47_B p47_W p47_Q p47_I6 (chunks 64 p47_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p47_C7x0
  ))
theorem p47_L : LowN p47_R p47_T 8 := lowSearch p47_B p47_I7 (by decide +kernel)
def p48_T : Nat := 0xffffffffffc08880ffffffffffc08880
def p48_R : List Nat := [0, 1, 2, 3, 4, 5]
def p48_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,6,22),(5,0,32)]
theorem p48_B : baseOK p48_T p48_R p48_E = true := by decide +kernel
def p48_Z : List SliceD := []
theorem p48_Y : ∀ s ∈ p48_Z, SliceN p48_R p48_T s := by intro s h; cases h
noncomputable def p48_C : List (Nat × List (Nat × Nat × Nat)) := []
def p48_P : List (Nat × Nat) := [(20,22),(5,7),(10,11),(3,7),(2,7),(6,7),(9,24),(6,22),(1,32),(0,32),(9,11),(2,32),(20,24),(3,11),(2,22),(4,32),(11,19),(8,32),(16,32)]
noncomputable def p48_K : List CutV := p48_C.map (mkCut p48_Z)
theorem p48_W : ∀ c ∈ p48_K, CutP p48_R p48_T c := cutsGood p48_Y (by decide +kernel)
theorem p48_Q : p48_P.all (sepOK p48_T) = true := by decide +kernel
def p48_D4 : List StD := []
theorem p48_I4 : LevelN p48_R p48_T 4 p48_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p48_D5 : List StD := [
([w3,w4,w2,w1,w0,w5],dL 0x0,dS 0x131211100f0e0d0c0b0a090807060504030201,dH 0x776e6cff76726eff75726cff746e68ff736c68ff727168ff706e65ff6665ff6f65ff6f65ff6e6d67ff6c6b67ff6a67ff696867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p48_C5x0 : levelOK p48_T p48_K p48_P 4 (p48_D4.map Prod.fst) ((p48_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p48_I5 : LevelN p48_R p48_T 5 p48_D5 := levelStep p48_B p48_W p48_Q p48_I4 (chunks 64 p48_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p48_C5x0
  ))
theorem p48_L : LowN p48_R p48_T 6 := lowSearch p48_B p48_I5 (by decide +kernel)
def p49_T : Nat := 0xfffffffffaf08880fffffffffaf08880
def p49_R : List Nat := [0, 1, 2, 3, 4, 5]
def p49_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,4,20),(5,0,32)]
theorem p49_B : baseOK p49_T p49_R p49_E = true := by decide +kernel
def p49_Z : List SliceD := []
theorem p49_Y : ∀ s ∈ p49_Z, SliceN p49_R p49_T s := by intro s h; cases h
noncomputable def p49_C : List (Nat × List (Nat × Nat × Nat)) := []
def p49_P : List (Nat × Nat) := [(24,25),(5,7),(4,7),(3,7),(2,7),(6,7),(1,32),(0,32),(9,11),(6,20),(4,20),(2,32),(20,24),(3,11),(0,20),(4,32),(11,19),(8,32),(16,32)]
noncomputable def p49_K : List CutV := p49_C.map (mkCut p49_Z)
theorem p49_W : ∀ c ∈ p49_K, CutP p49_R p49_T c := cutsGood p49_Y (by decide +kernel)
theorem p49_Q : p49_P.all (sepOK p49_T) = true := by decide +kernel
def p49_D4 : List StD := []
theorem p49_I4 : LevelN p49_R p49_T 4 p49_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p49_D5 : List StD := [
([w3,w4,w2,w1,w0,w5],dL 0x0,dS 0x131211100f0e0d0c0b0a090807060504030201,dH 0x776f6cff76726cff75726fff746c68ff736f68ff727168ff706c66ff6f6e66ff6d66ff6d66ff6c6b65ff6a65ff6a65ff696865ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p49_C5x0 : levelOK p49_T p49_K p49_P 4 (p49_D4.map Prod.fst) ((p49_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p49_I5 : LevelN p49_R p49_T 5 p49_D5 := levelStep p49_B p49_W p49_Q p49_I4 (chunks 64 p49_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p49_C5x0
  ))
theorem p49_L : LowN p49_R p49_T 6 := lowSearch p49_B p49_I5 (by decide +kernel)
def p50_T : Nat := 0xff88fc88ff88fc88ff88fc88ff88fc88
def p50_R : List Nat := [0, 1, 2, 3, 4]
def p50_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,2,10),(4,8,24)]
theorem p50_B : baseOK p50_T p50_R p50_E = true := by decide +kernel
theorem p50_S0 : SliceN p50_R p50_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0, 1, 3, 4]) := mkSlice (w:=0) p50_B p20_B p20_L (by decide +kernel)
def p50_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0, 1, 3, 4])]
theorem p50_Y : ∀ s ∈ p50_Z, SliceN p50_R p50_T s := by
  unfold p50_Z
  simp only [List.forall_mem_cons]
  exact ⟨p50_S0,by simp⟩
noncomputable def p50_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p50_P : List (Nat × Nat) := [(8,10),(1,3),(2,3),(3,6),(2,7),(5,12),(2,10),(3,18),(2,19),(3,5),(1,7),(3,17),(1,19),(6,10),(0,12),(8,12)]
noncomputable def p50_K : List CutV := p50_C.map (mkCut p50_Z)
theorem p50_W : ∀ c ∈ p50_K, CutP p50_R p50_T c := cutsGood p50_Y (by decide +kernel)
theorem p50_Q : p50_P.all (sepOK p50_T) = true := by decide +kernel
def p50_D3 : List StD := []
theorem p50_I3 : LevelN p50_R p50_T 3 p50_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p50_D4 : List StD := [
([w3,w4,w2,w1,w0],dL 0x1,dS 0x100f0e0d0c0b0a090807060504030201,dH 0x1ff7401ff73726bff717065ff6665ff6f6e65ff6d6c67ff6b6a67ff696867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p50_C4x0 : levelOK p50_T p50_K p50_P 3 (p50_D3.map Prod.fst) ((p50_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p50_I4 : LevelN p50_R p50_T 4 p50_D4 := levelStep p50_B p50_W p50_Q p50_I3 (chunks 64 p50_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p50_C4x0
  ))
theorem p50_L : LowN p50_R p50_T 5 := lowSearch p50_B p50_I4 (by decide +kernel)
def p51_T : Nat := 0xfaf0fac0faf0fac0faf0fac0faf0fac0
def p51_R : List Nat := [0, 1, 2, 3, 4]
def p51_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,4,20)]
theorem p51_B : baseOK p51_T p51_R p51_E = true := by decide +kernel
theorem p51_S0 : SliceN p51_R p51_T (0x33333333333333333333333333333333,4,[0, 2, 3, 4]) := mkSlice (w:=0) p51_B p46_B p46_L (by decide +kernel)
def p51_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0, 2, 3, 4])]
theorem p51_Y : ∀ s ∈ p51_Z, SliceN p51_R p51_T s := by
  unfold p51_Z
  simp only [List.forall_mem_cons]
  exact ⟨p51_S0,by simp⟩
noncomputable def p51_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p51_P : List (Nat × Nat) := [(4,6),(5,6),(4,7),(2,6),(3,6),(2,7),(4,12),(1,9),(8,9),(5,20),(4,20),(8,12),(3,9)]
noncomputable def p51_K : List CutV := p51_C.map (mkCut p51_Z)
theorem p51_W : ∀ c ∈ p51_K, CutP p51_R p51_T c := cutsGood p51_Y (by decide +kernel)
theorem p51_Q : p51_P.all (sepOK p51_T) = true := by decide +kernel
def p51_D3 : List StD := []
theorem p51_I3 : LevelN p51_R p51_T 3 p51_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p51_D4 : List StD := [
([w3,w4,w2,w1,w0],dL 0x1,dS 0xd0c0b0a090807060504030201,dH 0x1ff01ff01ff6501ff716b65ff7068ff6f6e6dff6c6bff6a6968ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p51_C4x0 : levelOK p51_T p51_K p51_P 3 (p51_D3.map Prod.fst) ((p51_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p51_I4 : LevelN p51_R p51_T 4 p51_D4 := levelStep p51_B p51_W p51_Q p51_I3 (chunks 64 p51_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p51_C4x0
  ))
theorem p51_L : LowN p51_R p51_T 5 := lowSearch p51_B p51_I4 (by decide +kernel)
def p52_T : Nat := 0xff88fa88ff88fa88ff88fa88ff88fa88
def p52_R : List Nat := [0, 1, 2, 3, 4]
def p52_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,1,9),(4,8,24)]
theorem p52_B : baseOK p52_T p52_R p52_E = true := by decide +kernel
theorem p52_S0 : SliceN p52_R p52_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0, 1, 3, 4]) := mkSlice (w:=0) p52_B p40_B p40_L (by decide +kernel)
def p52_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0, 1, 3, 4])]
theorem p52_Y : ∀ s ∈ p52_Z, SliceN p52_R p52_T s := by
  unfold p52_Z
  simp only [List.forall_mem_cons]
  exact ⟨p52_S0,by simp⟩
noncomputable def p52_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p52_P : List (Nat × Nat) := [(8,9),(1,3),(0,3),(3,6),(2,7),(2,3),(3,18),(2,19),(3,5),(1,7),(6,12),(1,9),(3,17),(1,19),(5,9),(0,12),(8,12)]
noncomputable def p52_K : List CutV := p52_C.map (mkCut p52_Z)
theorem p52_W : ∀ c ∈ p52_K, CutP p52_R p52_T c := cutsGood p52_Y (by decide +kernel)
theorem p52_Q : p52_P.all (sepOK p52_T) = true := by decide +kernel
def p52_D3 : List StD := []
theorem p52_I3 : LevelN p52_R p52_T 3 p52_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p52_D4 : List StD := [
([w3,w4,w2,w1,w0],dL 0x1,dS 0x11100f0e0d0c0b0a090807060504030201,dH 0x1ff7501ff747370ff727166ff706f66ff6e6d66ff6c6b65ff6a65ff696865ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p52_C4x0 : levelOK p52_T p52_K p52_P 3 (p52_D3.map Prod.fst) ((p52_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p52_I4 : LevelN p52_R p52_T 4 p52_D4 := levelStep p52_B p52_W p52_Q p52_I3 (chunks 64 p52_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p52_C4x0
  ))
theorem p52_L : LowN p52_R p52_T 5 := lowSearch p52_B p52_I4 (by decide +kernel)
def p53_T : Nat := 0xffc0fac0ffc0fac0ffc0fac0ffc0fac0
def p53_R : List Nat := [0, 1, 2, 3, 4]
def p53_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,8,24)]
theorem p53_B : baseOK p53_T p53_R p53_E = true := by decide +kernel
theorem p53_S0 : SliceN p53_R p53_T (0x55555555555555555555555555555555,4,[1, 2, 3, 4]) := mkSlice (w:=0) p53_B p20_B p20_L (by decide +kernel)
def p53_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1, 2, 3, 4])]
theorem p53_Y : ∀ s ∈ p53_Z, SliceN p53_R p53_T s := by
  unfold p53_Z
  simp only [List.forall_mem_cons]
  exact ⟨p53_S0,by simp⟩
noncomputable def p53_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p53_P : List (Nat × Nat) := [(4,6),(5,6),(4,7),(2,6),(3,6),(2,7),(4,12),(1,9),(8,9)]
noncomputable def p53_K : List CutV := p53_C.map (mkCut p53_Z)
theorem p53_W : ∀ c ∈ p53_K, CutP p53_R p53_T c := cutsGood p53_Y (by decide +kernel)
theorem p53_Q : p53_P.all (sepOK p53_T) = true := by decide +kernel
def p53_D3 : List StD := []
theorem p53_I3 : LevelN p53_R p53_T 3 p53_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p53_D4 : List StD := [
([w3,w4,w2,w1,w0],dL 0x1,dS 0x90807060504030201,dH 0x1ff01ff01ff01ff01ff01ff6d01ff6c6bff6a6968ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p53_C4x0 : levelOK p53_T p53_K p53_P 3 (p53_D3.map Prod.fst) ((p53_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p53_I4 : LevelN p53_R p53_T 4 p53_D4 := levelStep p53_B p53_W p53_Q p53_I3 (chunks 64 p53_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p53_C4x0
  ))
theorem p53_L : LowN p53_R p53_T 5 := lowSearch p53_B p53_I4 (by decide +kernel)
def p54_T : Nat := 0xfaf08880faf08880faf08880faf08880
def p54_R : List Nat := [0, 1, 2, 3, 4]
def p54_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,4,20)]
theorem p54_B : baseOK p54_T p54_R p54_E = true := by decide +kernel
def p54_Z : List SliceD := []
theorem p54_Y : ∀ s ∈ p54_Z, SliceN p54_R p54_T s := by intro s h; cases h
noncomputable def p54_C : List (Nat × List (Nat × Nat × Nat)) := []
def p54_P : List (Nat × Nat) := [(24,25),(5,7),(4,7),(3,7),(2,7),(6,7),(9,11),(6,20),(4,20),(20,24),(3,11),(0,20),(11,19)]
noncomputable def p54_K : List CutV := p54_C.map (mkCut p54_Z)
theorem p54_W : ∀ c ∈ p54_K, CutP p54_R p54_T c := cutsGood p54_Y (by decide +kernel)
theorem p54_Q : p54_P.all (sepOK p54_T) = true := by decide +kernel
def p54_D3 : List StD := []
theorem p54_I3 : LevelN p54_R p54_T 3 p54_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p54_D4 : List StD := [
([w3,w4,w2,w1,w0],dL 0x0,dS 0xd0c0b0a090807060504030201,dH 0x716f6dff706d68ff6f6e68ff6d6c66ff6b66ff6b66ff6a65ff6a65ff696865ff676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p54_C4x0 : levelOK p54_T p54_K p54_P 3 (p54_D3.map Prod.fst) ((p54_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p54_I4 : LevelN p54_R p54_T 4 p54_D4 := levelStep p54_B p54_W p54_Q p54_I3 (chunks 64 p54_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p54_C4x0
  ))
theorem p54_L : LowN p54_R p54_T 5 := lowSearch p54_B p54_I4 (by decide +kernel)
def p55_T : Nat := 0xffc08880ffc08880ffc08880ffc08880
def p55_R : List Nat := [0, 1, 2, 3, 4]
def p55_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,6,22)]
theorem p55_B : baseOK p55_T p55_R p55_E = true := by decide +kernel
def p55_Z : List SliceD := []
theorem p55_Y : ∀ s ∈ p55_Z, SliceN p55_R p55_T s := by intro s h; cases h
noncomputable def p55_C : List (Nat × List (Nat × Nat × Nat)) := []
def p55_P : List (Nat × Nat) := [(20,22),(5,7),(10,11),(3,7),(2,7),(6,7),(9,24),(6,22),(9,11),(20,24),(3,11),(2,22),(11,19)]
noncomputable def p55_K : List CutV := p55_C.map (mkCut p55_Z)
theorem p55_W : ∀ c ∈ p55_K, CutP p55_R p55_T c := cutsGood p55_Y (by decide +kernel)
theorem p55_Q : p55_P.all (sepOK p55_T) = true := by decide +kernel
def p55_D3 : List StD := []
theorem p55_I3 : LevelN p55_R p55_T 3 p55_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p55_D4 : List StD := [
([w3,w4,w2,w1,w0],dL 0x0,dS 0xd0c0b0a090807060504030201,dH 0x716f6cff706c68ff6f6e68ff6665ff6d65ff6d65ff6c6b67ff6a67ff696867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p55_C4x0 : levelOK p55_T p55_K p55_P 3 (p55_D3.map Prod.fst) ((p55_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p55_I4 : LevelN p55_R p55_T 4 p55_D4 := levelStep p55_B p55_W p55_Q p55_I3 (chunks 64 p55_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p55_C4x0
  ))
theorem p55_L : LowN p55_R p55_T 5 := lowSearch p55_B p55_I4 (by decide +kernel)
def ptopT : Nat := 0xfffffffffaf08880ffc08880fac08880
def ptopR : List Nat := [0, 1, 2, 3, 4, 5, 6]
def ptopE : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,6,22),(5,24,56),(6,20,84)]
theorem ptopB : baseOK ptopT ptopR ptopE = true := by decide +kernel
theorem ptopS0 : SliceN ptopR ptopT (0x55555555555555555555555555555555,7,[1, 2, 3, 4, 5, 6]) := mkSlice (w:=0) ptopB p2_B p2_L (by decide +kernel)
theorem ptopS1 : SliceN ptopR ptopT (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5, 6]) := mkSlice (w:=1) ptopB p8_B p8_L (by decide +kernel)
theorem ptopS2 : SliceN ptopR ptopT (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[0, 1, 3, 4, 5, 6]) := mkSlice (w:=4) ptopB p14_B p14_L (by decide +kernel)
theorem ptopS3 : SliceN ptopR ptopT (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,7,[0, 1, 3, 4, 5, 6]) := mkSlice (w:=0) ptopB p18_B p18_L (by decide +kernel)
theorem ptopS4 : SliceN ptopR ptopT (0xff00ff00ff00ff00ff00ff00ff00ff00,7,[0, 1, 2, 4, 5, 6]) := mkSlice (w:=8) ptopB p24_B p24_L (by decide +kernel)
theorem ptopS5 : SliceN ptopR ptopT (0xff00ff00ff00ff00ff00ff00ff00ff,7,[0, 1, 2, 4, 5, 6]) := mkSlice (w:=0) ptopB p29_B p29_L (by decide +kernel)
theorem ptopS6 : SliceN ptopR ptopT (0xffff0000ffff0000ffff0000ffff0000,7,[0, 1, 2, 3, 5, 6]) := mkSlice (w:=16) ptopB p32_B p32_L (by decide +kernel)
theorem ptopS7 : SliceN ptopR ptopT (0x33333333333333333333333333333333,7,[0, 2, 3, 4, 5, 6]) := mkSlice (w:=0) ptopB p36_B p36_L (by decide +kernel)
theorem ptopS8 : SliceN ptopR ptopT (0x500050005000500050005000500050,4,[1, 4, 5, 6]) := mkSlice (w:=4) ptopB p6_B p6_L (by decide +kernel)
theorem ptopS9 : SliceN ptopR ptopT (0xc0c00000c0c00000c0c00000c0c0000,4,[0, 3, 5, 6]) := mkSlice (w:=18) ptopB p20_B p20_L (by decide +kernel)
theorem ptopS10 : SliceN ptopR ptopT (0x50505050505050505050505050505050,5,[1, 3, 4, 5, 6]) := mkSlice (w:=4) ptopB p15_B p15_L (by decide +kernel)
theorem ptopS11 : SliceN ptopR ptopT (0x11001100110011001100110011001100,4,[2, 4, 5, 6]) := mkSlice (w:=8) ptopB p20_B p20_L (by decide +kernel)
theorem ptopS12 : SliceN ptopR ptopT (0x20202020202020202020202020202020,4,[3, 4, 5, 6]) := mkSlice (w:=5) ptopB p6_B p6_L (by decide +kernel)
theorem ptopS13 : SliceN ptopR ptopT (0x44004400440044004400440044004400,4,[2, 4, 5, 6]) := mkSlice (w:=10) ptopB p20_B p20_L (by decide +kernel)
theorem ptopS14 : SliceN ptopR ptopT (0xaa000000aa000000aa000000aa0000,4,[1, 2, 5, 6]) := mkSlice (w:=17) ptopB p6_B p6_L (by decide +kernel)
theorem ptopS15 : SliceN ptopR ptopT (0xffffffff,7,[0, 1, 2, 3, 4]) := mkSlice (w:=0) ptopB p38_B p38_L (by decide +kernel)
theorem ptopS16 : SliceN ptopR ptopT (0xcccccccccccccccccccccccccccccccc,7,[0, 2, 3, 4, 5, 6]) := mkSlice (w:=2) ptopB p42_B p42_L (by decide +kernel)
theorem ptopS17 : SliceN ptopR ptopT (0x33003300330033003300330033003300,5,[0, 2, 4, 5, 6]) := mkSlice (w:=8) ptopB p25_B p25_L (by decide +kernel)
theorem ptopS18 : SliceN ptopR ptopT (0x10101010101010101010101010101010,4,[3, 4, 5, 6]) := mkSlice (w:=4) ptopB p6_B p6_L (by decide +kernel)
theorem ptopS19 : SliceN ptopR ptopT (0x550055005500550055005500550055,5,[1, 2, 4, 5, 6]) := mkSlice (w:=0) ptopB p30_B p30_L (by decide +kernel)
theorem ptopS20 : SliceN ptopR ptopT (0x3030303030303030303030303030303,5,[0, 3, 4, 5, 6]) := mkSlice (w:=0) ptopB p19_B p19_L (by decide +kernel)
theorem ptopS21 : SliceN ptopR ptopT (0xffffffff00000000ffffffff,8,[0, 1, 2, 3, 4, 6]) := mkSlice (w:=0) ptopB p45_B p45_L (by decide +kernel)
theorem ptopS22 : SliceN ptopR ptopT (0x55550000555500005555000055550000,5,[1, 2, 3, 5, 6]) := mkSlice (w:=16) ptopB p5_B p5_L (by decide +kernel)
theorem ptopS23 : SliceN ptopR ptopT (0x333300000000000033330000,4,[0, 2, 3, 6]) := mkSlice (w:=16) ptopB p46_B p46_L (by decide +kernel)
theorem ptopS24 : SliceN ptopR ptopT (0xffffffffffffffff,8,[0, 1, 2, 3, 4, 5]) := mkSlice (w:=0) ptopB p47_B p47_L (by decide +kernel)
theorem ptopS25 : SliceN ptopR ptopT (0x5555000055550000,4,[1, 2, 3, 5]) := mkSlice (w:=16) ptopB p20_B p20_L (by decide +kernel)
theorem ptopS26 : SliceN ptopR ptopT (0xffffffff00000000ffffffff00000000,6,[0, 1, 2, 3, 4, 6]) := mkSlice (w:=32) ptopB p48_B p48_L (by decide +kernel)
theorem ptopS27 : SliceN ptopR ptopT (0x333333330000000033333333,5,[0, 2, 3, 4, 6]) := mkSlice (w:=0) ptopB p37_B p37_L (by decide +kernel)
theorem ptopS28 : SliceN ptopR ptopT (0xffffffffffffffff0000000000000000,6,[0, 1, 2, 3, 4, 5]) := mkSlice (w:=64) ptopB p49_B p49_L (by decide +kernel)
theorem ptopS29 : SliceN ptopR ptopT (0x5555555555555555,5,[1, 2, 3, 4, 5]) := mkSlice (w:=0) ptopB p7_B p7_L (by decide +kernel)
theorem ptopS30 : SliceN ptopR ptopT (0xaaaa0000aaaa0000aaaa0000aaaa0000,5,[1, 2, 3, 5, 6]) := mkSlice (w:=17) ptopB p33_B p33_L (by decide +kernel)
theorem ptopS31 : SliceN ptopR ptopT (0x3030000030300000303000003030000,4,[0, 3, 5, 6]) := mkSlice (w:=16) ptopB p20_B p20_L (by decide +kernel)
theorem ptopS32 : SliceN ptopR ptopT (0x550000005500000055000000550000,4,[1, 2, 5, 6]) := mkSlice (w:=16) ptopB p6_B p6_L (by decide +kernel)
theorem ptopS33 : SliceN ptopR ptopT (0xcccc0000cccc0000cccc0000cccc0000,5,[0, 2, 3, 5, 6]) := mkSlice (w:=18) ptopB p35_B p35_L (by decide +kernel)
theorem ptopS34 : SliceN ptopR ptopT (0x33330000333300003333000033330000,5,[0, 2, 3, 5, 6]) := mkSlice (w:=16) ptopB p34_B p34_L (by decide +kernel)
theorem ptopS35 : SliceN ptopR ptopT (0x11111111111111111111111111111111,5,[2, 3, 4, 5, 6]) := mkSlice (w:=0) ptopB p3_B p3_L (by decide +kernel)
theorem ptopS36 : SliceN ptopR ptopT (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,5,[1, 3, 4, 5, 6]) := mkSlice (w:=5) ptopB p10_B p10_L (by decide +kernel)
theorem ptopS37 : SliceN ptopR ptopT (0xaaaaaaaa00000000aaaaaaaa,5,[1, 2, 3, 4, 6]) := mkSlice (w:=1) ptopB p12_B p12_L (by decide +kernel)
theorem ptopS38 : SliceN ptopR ptopT (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,5,[0, 3, 4, 5, 6]) := mkSlice (w:=2) ptopB p21_B p21_L (by decide +kernel)
theorem ptopS39 : SliceN ptopR ptopT (0xcc00cc00cc00cc00cc00cc00cc00cc00,5,[0, 2, 4, 5, 6]) := mkSlice (w:=10) ptopB p26_B p26_L (by decide +kernel)
theorem ptopS40 : SliceN ptopR ptopT (0xaa00aa00aa00aa00aa00aa00aa00aa,5,[1, 2, 4, 5, 6]) := mkSlice (w:=1) ptopB p11_B p11_L (by decide +kernel)
theorem ptopS41 : SliceN ptopR ptopT (0xcccccccccccccccc,5,[0, 2, 3, 4, 5]) := mkSlice (w:=2) ptopB p43_B p43_L (by decide +kernel)
theorem ptopS42 : SliceN ptopR ptopT (0xaaaaaaaa00000000aaaaaaaa00000000,5,[1, 2, 3, 4, 6]) := mkSlice (w:=33) ptopB p13_B p13_L (by decide +kernel)
theorem ptopS43 : SliceN ptopR ptopT (0xcccccccccccccccc0000000000000000,5,[0, 2, 3, 4, 5]) := mkSlice (w:=66) ptopB p44_B p44_L (by decide +kernel)
theorem ptopS44 : SliceN ptopR ptopT (0x22222222222222222222222222222222,5,[2, 3, 4, 5, 6]) := mkSlice (w:=1) ptopB p9_B p9_L (by decide +kernel)
theorem ptopS45 : SliceN ptopR ptopT (0xcccccccc,4,[0, 2, 3, 4]) := mkSlice (w:=2) ptopB p41_B p41_L (by decide +kernel)
theorem ptopS46 : SliceN ptopR ptopT (0x44444444444444444444444444444444,5,[2, 3, 4, 5, 6]) := mkSlice (w:=2) ptopB p4_B p4_L (by decide +kernel)
theorem ptopS47 : SliceN ptopR ptopT (0xaaaaaaaa,4,[1, 2, 3, 4]) := mkSlice (w:=1) ptopB p40_B p40_L (by decide +kernel)
theorem ptopS48 : SliceN ptopR ptopT (0xf000f000f000f000f000f000f000f00,5,[0, 1, 4, 5, 6]) := mkSlice (w:=8) ptopB p22_B p22_L (by decide +kernel)
theorem ptopS49 : SliceN ptopR ptopT (0xf000f00000000000f000f0,4,[0, 1, 4, 6]) := mkSlice (w:=4) ptopB p20_B p20_L (by decide +kernel)
theorem ptopS50 : SliceN ptopR ptopT (0xff00ff00ff00ff000000000000000000,5,[0, 1, 2, 4, 5]) := mkSlice (w:=72) ptopB p28_B p28_L (by decide +kernel)
theorem ptopS51 : SliceN ptopR ptopT (0xaaaaaaaa00000000,4,[1, 2, 3, 4]) := mkSlice (w:=33) ptopB p40_B p40_L (by decide +kernel)
theorem ptopS52 : SliceN ptopR ptopT (0xf0f0f0f000000000f0f0f0f000000000,5,[0, 1, 3, 4, 6]) := mkSlice (w:=36) ptopB p17_B p17_L (by decide +kernel)
theorem ptopS53 : SliceN ptopR ptopT (0xf0f0f0f000000000f0f0f0f0,5,[0, 1, 3, 4, 6]) := mkSlice (w:=4) ptopB p50_B p50_L (by decide +kernel)
theorem ptopS54 : SliceN ptopR ptopT (0xf0f0f0f0f0f0f0f,5,[0, 1, 3, 4, 5]) := mkSlice (w:=0) ptopB p23_B p23_L (by decide +kernel)
theorem ptopS55 : SliceN ptopR ptopT (0xff00ff0000000000ff00ff,5,[0, 1, 2, 4, 6]) := mkSlice (w:=0) ptopB p31_B p31_L (by decide +kernel)
theorem ptopS56 : SliceN ptopR ptopT (0xf0f0f0f0,4,[0, 1, 3, 4]) := mkSlice (w:=4) ptopB p6_B p6_L (by decide +kernel)
theorem ptopS57 : SliceN ptopR ptopT (0xffff000000000000ffff0000,5,[0, 1, 2, 3, 6]) := mkSlice (w:=16) ptopB p51_B p51_L (by decide +kernel)
theorem ptopS58 : SliceN ptopR ptopT (0xff00ff00ff00ff00,5,[0, 1, 2, 4, 5]) := mkSlice (w:=8) ptopB p52_B p52_L (by decide +kernel)
theorem ptopS59 : SliceN ptopR ptopT (0x3000300030003000300030003000300,4,[0, 4, 5, 6]) := mkSlice (w:=8) ptopB p20_B p20_L (by decide +kernel)
theorem ptopS60 : SliceN ptopR ptopT (0xffff0000ffff0000,5,[0, 1, 2, 3, 5]) := mkSlice (w:=16) ptopB p53_B p53_L (by decide +kernel)
theorem ptopS61 : SliceN ptopR ptopT (0xffffffff0000000000000000,5,[0, 1, 2, 3, 4]) := mkSlice (w:=64) ptopB p54_B p54_L (by decide +kernel)
theorem ptopS62 : SliceN ptopR ptopT (0xf000f000f000f000f000f000f000f0,5,[0, 1, 4, 5, 6]) := mkSlice (w:=4) ptopB p16_B p16_L (by decide +kernel)
theorem ptopS63 : SliceN ptopR ptopT (0xf000f000f000f00,4,[0, 1, 4, 5]) := mkSlice (w:=8) ptopB p40_B p40_L (by decide +kernel)
theorem ptopS64 : SliceN ptopR ptopT (0xff00ff00,4,[0, 1, 2, 4]) := mkSlice (w:=8) ptopB p27_B p27_L (by decide +kernel)
theorem ptopS65 : SliceN ptopR ptopT (0xcccccccc0000000000000000,4,[0, 2, 3, 4]) := mkSlice (w:=66) ptopB p41_B p41_L (by decide +kernel)
theorem ptopS66 : SliceN ptopR ptopT (0xffffffff00000000,5,[0, 1, 2, 3, 4]) := mkSlice (w:=32) ptopB p55_B p55_L (by decide +kernel)
theorem ptopS67 : SliceN ptopR ptopT (0xf0f0f0f000000000,4,[0, 1, 3, 4]) := mkSlice (w:=36) ptopB p6_B p6_L (by decide +kernel)
theorem ptopS68 : SliceN ptopR ptopT (0xff00ff000000000000000000,4,[0, 1, 2, 4]) := mkSlice (w:=72) ptopB p27_B p27_L (by decide +kernel)
def ptopZ : List SliceD := [(0x55555555555555555555555555555555,7,[1, 2, 3, 4, 5, 6]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5, 6]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[0, 1, 3, 4, 5, 6]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,7,[0, 1, 3, 4, 5, 6]),(0xff00ff00ff00ff00ff00ff00ff00ff00,7,[0, 1, 2, 4, 5, 6]),(0xff00ff00ff00ff00ff00ff00ff00ff,7,[0, 1, 2, 4, 5, 6]),(0xffff0000ffff0000ffff0000ffff0000,7,[0, 1, 2, 3, 5, 6]),(0x33333333333333333333333333333333,7,[0, 2, 3, 4, 5, 6]),(0x500050005000500050005000500050,4,[1, 4, 5, 6]),(0xc0c00000c0c00000c0c00000c0c0000,4,[0, 3, 5, 6]),(0x50505050505050505050505050505050,5,[1, 3, 4, 5, 6]),(0x11001100110011001100110011001100,4,[2, 4, 5, 6]),(0x20202020202020202020202020202020,4,[3, 4, 5, 6]),(0x44004400440044004400440044004400,4,[2, 4, 5, 6]),(0xaa000000aa000000aa000000aa0000,4,[1, 2, 5, 6]),(0xffffffff,7,[0, 1, 2, 3, 4]),(0xcccccccccccccccccccccccccccccccc,7,[0, 2, 3, 4, 5, 6]),(0x33003300330033003300330033003300,5,[0, 2, 4, 5, 6]),(0x10101010101010101010101010101010,4,[3, 4, 5, 6]),(0x550055005500550055005500550055,5,[1, 2, 4, 5, 6]),(0x3030303030303030303030303030303,5,[0, 3, 4, 5, 6]),(0xffffffff00000000ffffffff,8,[0, 1, 2, 3, 4, 6]),(0x55550000555500005555000055550000,5,[1, 2, 3, 5, 6]),(0x333300000000000033330000,4,[0, 2, 3, 6]),(0xffffffffffffffff,8,[0, 1, 2, 3, 4, 5]),(0x5555000055550000,4,[1, 2, 3, 5]),(0xffffffff00000000ffffffff00000000,6,[0, 1, 2, 3, 4, 6]),(0x333333330000000033333333,5,[0, 2, 3, 4, 6]),(0xffffffffffffffff0000000000000000,6,[0, 1, 2, 3, 4, 5]),(0x5555555555555555,5,[1, 2, 3, 4, 5]),(0xaaaa0000aaaa0000aaaa0000aaaa0000,5,[1, 2, 3, 5, 6]),(0x3030000030300000303000003030000,4,[0, 3, 5, 6]),(0x550000005500000055000000550000,4,[1, 2, 5, 6]),(0xcccc0000cccc0000cccc0000cccc0000,5,[0, 2, 3, 5, 6]),(0x33330000333300003333000033330000,5,[0, 2, 3, 5, 6]),(0x11111111111111111111111111111111,5,[2, 3, 4, 5, 6]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,5,[1, 3, 4, 5, 6]),(0xaaaaaaaa00000000aaaaaaaa,5,[1, 2, 3, 4, 6]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,5,[0, 3, 4, 5, 6]),(0xcc00cc00cc00cc00cc00cc00cc00cc00,5,[0, 2, 4, 5, 6]),(0xaa00aa00aa00aa00aa00aa00aa00aa,5,[1, 2, 4, 5, 6]),(0xcccccccccccccccc,5,[0, 2, 3, 4, 5]),(0xaaaaaaaa00000000aaaaaaaa00000000,5,[1, 2, 3, 4, 6]),(0xcccccccccccccccc0000000000000000,5,[0, 2, 3, 4, 5]),(0x22222222222222222222222222222222,5,[2, 3, 4, 5, 6]),(0xcccccccc,4,[0, 2, 3, 4]),(0x44444444444444444444444444444444,5,[2, 3, 4, 5, 6]),(0xaaaaaaaa,4,[1, 2, 3, 4]),(0xf000f000f000f000f000f000f000f00,5,[0, 1, 4, 5, 6]),(0xf000f00000000000f000f0,4,[0, 1, 4, 6]),(0xff00ff00ff00ff000000000000000000,5,[0, 1, 2, 4, 5]),(0xaaaaaaaa00000000,4,[1, 2, 3, 4]),(0xf0f0f0f000000000f0f0f0f000000000,5,[0, 1, 3, 4, 6]),(0xf0f0f0f000000000f0f0f0f0,5,[0, 1, 3, 4, 6]),(0xf0f0f0f0f0f0f0f,5,[0, 1, 3, 4, 5]),(0xff00ff0000000000ff00ff,5,[0, 1, 2, 4, 6]),(0xf0f0f0f0,4,[0, 1, 3, 4]),(0xffff000000000000ffff0000,5,[0, 1, 2, 3, 6]),(0xff00ff00ff00ff00,5,[0, 1, 2, 4, 5]),(0x3000300030003000300030003000300,4,[0, 4, 5, 6]),(0xffff0000ffff0000,5,[0, 1, 2, 3, 5]),(0xffffffff0000000000000000,5,[0, 1, 2, 3, 4]),(0xf000f000f000f000f000f000f000f0,5,[0, 1, 4, 5, 6]),(0xf000f000f000f00,4,[0, 1, 4, 5]),(0xff00ff00,4,[0, 1, 2, 4]),(0xcccccccc0000000000000000,4,[0, 2, 3, 4]),(0xffffffff00000000,5,[0, 1, 2, 3, 4]),(0xf0f0f0f000000000,4,[0, 1, 3, 4]),(0xff00ff000000000000000000,4,[0, 1, 2, 4])]
theorem ptopY : ∀ s ∈ ptopZ, SliceN ptopR ptopT s := by
  unfold ptopZ
  simp only [List.forall_mem_cons]
  exact ⟨ptopS0,ptopS1,ptopS2,ptopS3,ptopS4,ptopS5,ptopS6,ptopS7,ptopS8,ptopS9,ptopS10,ptopS11,ptopS12,ptopS13,ptopS14,ptopS15,ptopS16,ptopS17,ptopS18,ptopS19,ptopS20,ptopS21,ptopS22,ptopS23,ptopS24,ptopS25,ptopS26,ptopS27,ptopS28,ptopS29,ptopS30,ptopS31,ptopS32,ptopS33,ptopS34,ptopS35,ptopS36,ptopS37,ptopS38,ptopS39,ptopS40,ptopS41,ptopS42,ptopS43,ptopS44,ptopS45,ptopS46,ptopS47,ptopS48,ptopS49,ptopS50,ptopS51,ptopS52,ptopS53,ptopS54,ptopS55,ptopS56,ptopS57,ptopS58,ptopS59,ptopS60,ptopS61,ptopS62,ptopS63,ptopS64,ptopS65,ptopS66,ptopS67,ptopS68,by simp⟩
noncomputable def ptopC : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2,dC 0x3,dC 0x4,dC 0x5,dC 0x6,dC 0x7,dC 0x2010208,dC 0x7040202010104,dC 0x4010202,dC 0x9,dC 0x3010207,dC 0xa,dC 0xb,dC 0x4010407,dC 0xc,dC 0xd,dC 0xe,dC 0x5010208,dC 0xf,dC 0x6050202010110,dC 0x8,dC 0x4010211,dC 0x12,dC 0x3020407,dC 0x13,dC 0x4020207,dC 0x6010201,dC 0x14,dC 0x15,dC 0x7050202010116,dC 0x4010402,dC 0x17,dC 0x7050302010116,dC 0x18,dC 0x7050302010119,dC 0x1a,dC 0x6050302010110,dC 0x2010110,dC 0x1b,dC 0x1c,dC 0x2010116,dC 0x1d,dC 0x1e,dC 0x2010119,dC 0x2010104,dC 0x1f,dC 0x11,dC 0x20,dC 0x3010408,dC 0x4010408,dC 0x21,dC 0x4010411,dC 0x4010401,dC 0x2010401,dC 0x22,dC 0x3010201,dC 0x2010106,dC 0x23,dC 0x4010101,dC 0x4010108,dC 0x24,dC 0x25,dC 0x2010216,dC 0x5010301,dC 0x5010308,dC 0x26,dC 0x2010219,dC 0x6010301,dC 0x6010308,dC 0x27,dC 0x28,dC 0x29,dC 0x2a,dC 0x2b,dC 0x2c,dC 0x2d,dC 0x2e,dC 0x2010316,dC 0x2010319,dC 0x2010101,dC 0x2010304,dC 0x7030202010101,dC 0x2010305,dC 0x201020b,dC 0x3010301,dC 0x2010307,dC 0x5040301,dC 0x2f,dC 0x2010416,dC 0x30,dC 0x2010419,dC 0x2010308,dC 0x3020202,dC 0x2010403,dC 0x2010406,dC 0x2010212,dC 0x2010407,dC 0x6040302,dC 0x4020402,dC 0x3010116,dC 0x31,dC 0x7050103010116,dC 0x5040101,dC 0x7060203010119,dC 0x3010110,dC 0x3010119,dC 0x3010404,dC 0x3010106,dC 0x4020401,dC 0x4010304,dC 0x4010303,dC 0x7020103010216,dC 0x7020103010219,dC 0x7020403010216,dC 0x7020403010219,dC 0x3010202,dC 0x2010211,dC 0x3010216,dC 0x6010202,dC 0x3010219,dC 0x3020301,dC 0x3020302,dC 0x32,dC 0x4020101,dC 0x7050103010216,dC 0x7050103010219,dC 0x5020301,dC 0x6020301,dC 0x33,dC 0x7060403010216,dC 0x6050402,dC 0x3010210,dC 0x6030202,dC 0x34,dC 0x7050303010316,dC 0x35,dC 0x7050303010319,dC 0x36,dC 0x3010316,dC 0x3010319,dC 0x3010307,dC 0x4010204,dC 0x3020114,dC 0x3010416,dC 0x37,dC 0x3010419,dC 0x3010406,dC 0x3010405,dC 0x4010203,dC 0x7030204010107,dC 0x7020203010108,dC 0x7020104010203,dC 0x7020104010206,dC 0x7030104010206,dC 0x7010204030105,dC 0x3010205,dC 0x4030403,dC 0x6030201,dC 0x6030203,dC 0x6040207030204010116,dC 0x7030204010116,dC 0x7030204010119,dC 0x7030304010116,dC 0x7030304010119,dC 0x6030304010110,dC 0x4010107,dC 0x4030402,dC 0x7050304010116,dC 0x7050304010119,dC 0x4010116,dC 0x4010110,dC 0x38,dC 0x4010119,dC 0x3010108,dC 0x3010104,dC 0x4010206,dC 0x5040203,dC 0x39,dC 0x6050403,dC 0x4030401,dC 0x3a,dC 0x4030101,dC 0x4010216,dC 0x5030301,dC 0x4010219,dC 0x6030301,dC 0x6010306,dC 0x3b,dC 0x7050304010319,dC 0x5010206,dC 0x4010316,dC 0x7060204010319,dC 0x4010319,dC 0x7060204030101,dC 0x7020204010416,dC 0x7020204010419,dC 0x7020304010416,dC 0x7020304010419,dC 0x4010416,dC 0x4010410,dC 0x7060204010416,dC 0x4010419,dC 0x3c,dC 0x4020102,dC 0x6020302,dC 0x5010116,dC 0x7060205010119,dC 0x5010110,dC 0x5010119,dC 0x5040302,dC 0x5010307,dC 0x5010216,dC 0x5010210,dC 0x7020105010216,dC 0x7020405010216,dC 0x7030105010216,dC 0x7030105010219,dC 0x7030405010216,dC 0x7030405010219,dC 0x6030405010210,dC 0x7040105010216,dC 0x7040105010219,dC 0x7040405010216,dC 0x7040405010219,dC 0x5010219,dC 0x6040301,dC 0x3d,dC 0x5010316,dC 0x5010310,dC 0x5010319,dC 0x5010207,dC 0x5010416,dC 0x5010410,dC 0x5010419,dC 0x4010404,dC 0x4010405,dC 0x16,dC 0x10,dC 0x5010211,dC 0x5010204,dC 0x5010205,dC 0x5030116,dC 0x7050106010219,dC 0x19,dC 0x5030110,dC 0x6040101,dC 0x3e,dC 0x6010219,dC 0x4020205,dC 0x7040203020107,dC 0x7010104020205,dC 0x7010104020204,dC 0x7030104020204,dC 0x7020204030103,dC 0x3020203,dC 0x4030405,dC 0x5020208,dC 0x5030205,dC 0x6030207040203020119,dC 0x7040203020116,dC 0x7040203020119,dC 0x7040303020116,dC 0x7040303020119,dC 0x6040303020110,dC 0x3020107,dC 0x4020411,dC 0x7050303020116,dC 0x7050303020119,dC 0x3020116,dC 0x3020119,dC 0x3020110,dC 0x3020404,dC 0x3f,dC 0x4020204,dC 0x3020106,dC 0x4030108,dC 0x4020408,dC 0x4030104,dC 0x6040205,dC 0x40,dC 0x5030308,dC 0x41,dC 0x6050305,dC 0x6040308,dC 0x4020108,dC 0x4020104,dC 0x3020216,dC 0x5020308,dC 0x5020304,dC 0x3020219,dC 0x6020308,dC 0x6020304,dC 0x4020404,dC 0x7050303020316,dC 0x3020316,dC 0x7060203020316,dC 0x3020319,dC 0x7050204020108,dC 0x7010203020416,dC 0x7010203020419,dC 0x7010303020416,dC 0x7010303020419,dC 0x3020410,dC 0x6050311,dC 0x7060403020416,dC 0x3020416,dC 0x3020419,dC 0x3020406,dC 0x3020104,dC 0x4020304,dC 0x4030111,dC 0x5030311,dC 0x42,dC 0x5040311,dC 0x4020116,dC 0x4020119,dC 0x7050104020119,dC 0x6040108,dC 0x7060204020116,dC 0x4020110,dC 0x4030408,dC 0x7010104020216,dC 0x7010104020219,dC 0x7010404020216,dC 0x7010404020219,dC 0x4020216,dC 0x4020219,dC 0x4020306,dC 0x4020305,dC 0x3020408,dC 0x3020411,dC 0x5020211,dC 0x4020210,dC 0x7050104020216,dC 0x7050104020219,dC 0x7060204020216,dC 0x7050304020316,dC 0x7050304020319,dC 0x4020316,dC 0x4020319,dC 0x4020307,dC 0x4020206,dC 0x3020115,dC 0x5030208,dC 0x4020416,dC 0x6030208,dC 0x4020419,dC 0x3020211,dC 0x3020403,dC 0x5020116,dC 0x5020119,dC 0x7060205020116,dC 0x5020110,dC 0x6030308,dC 0x6040311,dC 0x6020307,dC 0x7010105020216,dC 0x7010105020219,dC 0x7010405020216,dC 0x5020210,dC 0x7030105020216,dC 0x7030105020219,dC 0x7030405020216,dC 0x7030405020219,dC 0x6040405020210,dC 0x5020216,dC 0x5020219,dC 0x7040105020216,dC 0x7040105020219,dC 0x7040405020216,dC 0x7040405020219,dC 0x5040308,dC 0x5020310,dC 0x5020316,dC 0x5020319,dC 0x6020207,dC 0x5040208,dC 0x5020416,dC 0x5020410,dC 0x5020419,dC 0x4020403,dC 0x5040110,dC 0x5040108,dC 0x43,dC 0x6020216,dC 0x6020203,dC 0x5040119,dC 0x6020206,dC 0x7050106020216,dC 0x7050304030116,dC 0x7050304030119,dC 0x4030116,dC 0x4030119,dC 0x5040304,dC 0x6040304,dC 0x4030110,dC 0x4030103010106,dC 0x4030103010104,dC 0x4030105,dC 0x5030217,dC 0x7010104030216,dC 0x7010104030219,dC 0x7010404030216,dC 0x7010404030219,dC 0x4020223,dC 0x4030103020106,dC 0x4030103020104,dC 0x4030103,dC 0x7020104030216,dC 0x7020104030219,dC 0x7020404030216,dC 0x7020404030219,dC 0x7050204030105,dC 0x4030106,dC 0x5030306,dC 0x5030305,dC 0x4030210,dC 0x7060204030103,dC 0x6030304,dC 0x6030303,dC 0x7050104030216,dC 0x7050104030219,dC 0x4030304,dC 0x4030306,dC 0x7050404030216,dC 0x4030216,dC 0x5030304,dC 0x4030219,dC 0x6030306,dC 0x4030316,dC 0x4030310,dC 0x6050304,dC 0x7060404030316,dC 0x4030319,dC 0x5040104,dC 0x6030204030319,dC 0x4030416,dC 0x6030204,dC 0x4030419,dC 0x4030410,dC 0x7060204030416,dC 0x6040106,dC 0x6040204030416,dC 0x6040303,dC 0x6040306,dC 0x7010205030116,dC 0x7010205030119,dC 0x7010305030116,dC 0x7010305030119,dC 0x6010305030110,dC 0x5030119,dC 0x7060205030119,dC 0x7060405030116,dC 0x5030207,dC 0x5030104,dC 0x6050104,dC 0x6040205030116,dC 0x5040303,dC 0x5030216,dC 0x5030219,dC 0x4030205,dC 0x5030210,dC 0x44,dC 0x7060405030216,dC 0x7040205030316,dC 0x7040205030319,dC 0x7040305030316,dC 0x6040305030310,dC 0x5030316,dC 0x5030319,dC 0x5030310,dC 0x7020205030416,dC 0x7020205030419,dC 0x7020305030416,dC 0x7020305030419,dC 0x5030416,dC 0x6040204,dC 0x5030419,dC 0x7060205030416,dC 0x5030410,dC 0x4030404,dC 0x4030203,dC 0x5040210,dC 0x45,dC 0x5040416,dC 0x5040410,dC 0x7050106030219,dC 0x6030316,dC 0x7050106030216,dC 0x6030219,dC 0x6030205040119,dC 0x7020205040116,dC 0x7020205040119,dC 0x7020305040116,dC 0x7020305040119,dC 0x6020305040110,dC 0x5040116,dC 0x7060205040116,dC 0x6050406,dC 0x6040207,dC 0x6030106,dC 0x6050106,dC 0x5040306,dC 0x5040305,dC 0x6040305,dC 0x5040216,dC 0x5040219,dC 0x7060405040219,dC 0x7030205040316,dC 0x7030305040316,dC 0x6030305040310,dC 0x5040316,dC 0x7060205040319,dC 0x5040319,dC 0x5040310,dC 0x7010205040416,dC 0x7010205040419,dC 0x4010306,dC 0x7010305040416,dC 0x7010305040419,dC 0x7060205040419,dC 0x7060405040416,dC 0x5040419,dC 0x7050106040219,dC 0x6040216,dC 0x7050106040216,dC 0x6040319,dC 0x6050319,dC 0x6050216,dC 0x6050316]
def ptopP : List (Nat × Nat) := [(6,7),(3,7),(3,11),(11,26),(24,25),(81,84),(7,20),(39,52),(7,18),(20,25),(11,14),(48,56),(40,56),(65,96),(20,84),(26,75),(34,96),(35,39),(11,67),(6,71),(56,88),(26,43),(88,89),(67,75),(70,71),(24,56),(32,96),(64,96),(15,26),(35,43),(24,28),(5,7),(7,21),(6,22),(20,28),(20,22),(12,28),(39,53),(67,71),(73,75),(35,56),(80,84),(68,84),(7,37),(38,39),(37,39),(9,25),(41,43),(67,99),(35,99),(68,100),(21,22),(10,11),(14,15),(52,54),(26,27),(68,85),(36,54),(40,104),(40,57),(42,43),(73,104),(13,15),(7,13),(50,56),(21,23),(68,86),(69,71),(38,100),(18,22),(81,85),(17,25),(69,85),(41,57),(65,97),(69,101),(73,105),(81,113),(21,85),(33,97),(4,7),(6,54),(50,58),(42,58),(70,86),(26,58),(70,102),(34,98),(38,102),(42,106),(50,114),(4,84),(21,29),(13,29),(45,61),(22,38),(50,54),(24,30),(52,56),(88,92),(19,23),(41,105),(2,7),(73,89),(38,54),(44,108),(26,30),(7,14),(77,85),(81,89),(2,11),(76,92),(76,108),(83,115),(51,115),(23,51),(51,55),(3,39),(41,56),(6,23),(3,15),(14,22),(22,70),(13,28),(7,19),(6,39),(7,70),(11,13),(46,58),(52,60),(14,30),(78,94),(21,25),(19,27),(1,11),(27,83),(83,91),(3,75),(70,84),(48,112),(13,25),(25,41),(14,28),(25,73),(5,71),(77,109),(78,110),(45,109),(46,110),(5,84),(36,84),(2,22),(7,35),(1,25),(80,112)]
noncomputable def ptopK : List CutV := ptopC.map (mkCut ptopZ)
theorem ptopW : ∀ c ∈ ptopK, CutP ptopR ptopT c := cutsGood ptopY (by decide +kernel)
theorem ptopQ : ptopP.all (sepOK ptopT) = true := by decide +kernel
def ptopD4 : List StD := []
theorem ptopI4 : LevelN ptopR ptopT 4 ptopD4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def ptopD5 : List StD := [
([w3,w4,w13,w0,w12,w11],dL 0x0,dS 0x850f1b151c2824206e2d02610105,dH 0x72706eff7170ff6f6eff6a67ff6867ff6867ff6d6bff6c6bff6c6bff6a67ff6665ff6965ff6665ff686765ff6665),
([w3,w4,w2,w1,w0,w275],dL 0x0,dS 0x154846038502312420280f0e0105,dH 0x6c68ff7268ff716fff6c68ff706dff6f6e6dff6c68ff6b69ff6a69ff6a69ff686765ff6665ff6665ff6665ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ptopC5x0 : levelOK ptopT ptopK ptopP 4 (ptopD4.map Prod.fst) ((ptopD5.drop (0*64)).take 64) = true := by decide +kernel
theorem ptopI5 : LevelN ptopR ptopT 5 ptopD5 := levelStep ptopB ptopW ptopQ ptopI4 (chunks 64 ptopD5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact ptopC5x0
  ))
set_option maxHeartbeats 0 in
noncomputable def ptopD6 : List StD := [
([w63,w4,w2,w1,w26,w5,w6],dL 0x0,dS 0x16151413120a11080706100f0e010d030c09020405,dH 0x79786eff776e6bff6c6bff766e69ff6a69ff6c6bff7067ff7567ff6c6bff746967ff73716eff7271ff6c6bff6a69ff7067ff6f6e65ff6dff6c6b65ff6a6965ff686765ff6665),
([w64,w3,w2,w1,w26,w5,w6],dL 0x0,dS 0x12221f0e2909111a1c0d28031802270417,dH 0x6e6dff6c6bff6c6bff6a69ff6e6d69ff746bff6867ff7567ff746b67ff7367ff6665ff726d65ff6c6bff716965ff706765ff6fff6e6dff6c6bff6a69ff6867ff6665),
([w48,w40,w1,w0,w5,w6],dL 0x6109709a099098,dS 0xe111a0f0c0d0a2b0612192d240b020105,dH 0x75747372ff706e04ff706e04ff0503ff716f03ff706f6e0403ff6d6502ff6c6502ff676502ff676502ff6b6601ff6a6601ff696601ff686601ff6766650201),
([w4,w110,w1,w0,w5,w6],dL 0x9c09b03f,dS 0x1a490612320f2e310e24540d2853200a0105,dH 0x7672716eff7572716bff76756e6bff0302ff0302ff75670302ff746501ff736501ff666501ff666501ff72716a68ff706f6e68ff6d6c6b68ff6a696867ff666501),
([w49,w2,w41,w0,w5,w6],dL 0x550fb0fd0fc053,dS 0xe111a0f2b18220d23172d030c0147051f,dH 0x75747372ff716e04ff6f6e04ff706902ff6a6902ff6a0402ff0503ff0503ff6f6e650403ff6d6902ff6c6601ff6b6601ff686601ff6a69660201ff68676665),
([w3,w2,w111,w0,w5,w6],dL 0xff0fe048,dS 0x18542017320f2d311a4922030c0147051f,dH 0x71706e6dff71706c6bff746e6d6bff756901ff6a6901ff6a6901ff0302ff0302ff74650302ff736901ff72717066ff6f6e6d66ff6c6b6866ff6a6901ff68676665),
([w42,w4,w7,w8,w5,w6],dL 0x18e18f,dS 0x1a68611f28322e315322174f0f124c0e2f0c490601200524,dH 0x7c77706dff7b6b02ff6c6b02ff736901ff7a6901ff790201ff78777065ff76756d65ff746b6502ff736901ff72717066ff6f6e6d66ff6c6b6866ff6a696601ff68676665),
([w42,w4,w2,w0,w5,w11],dL 0x821910c3,dS 0x690f613368320c2e310e222b46281e0601200524,dH 0x777203ff6e6d02ff786d02ff77726c69ff76756f69ff746d02ff73726b65ff71706f65ff6e6d6765ff6c6b6965ff686601ff6a6601ff686601ff69686601ff68676665),
([w3,w43,w1,w0,w12,w6],dL 0x8919612b,dS 0x686e3b602817320f2d311a2f0d480c01020524,dH 0x6e6d03ff776b02ff6c6b02ff76757069ff6e6d6a69ff746b02ff736501ff676501ff676501ff73696501ff72717066ff6f6e6d66ff6c6b6866ff6a696866ff68676665),
([w3,w43,w7,w8,w5,w6],dL 0x197198,dS 0x686918591256542217320f2d311a2f0c471f01020524,dH 0x71706e6dff7a6b02ff6c6b02ff6a6901ff796901ff690201ff78777065ff76756d65ff746b6502ff736901ff72717066ff6f6e6d66ff6c6b6866ff6a696601ff68676665),
([w3,w4,w8,w13,w0,w12,w6],dL 0x3100d,dS 0x1b180f1a1c0d242320172d02610105,dH 0x706fff7301ff6f01ff727167ff6867ff6801ff716cff706f6cff6eff01ff0201ff0201ff6d6bff0201ff6c6b01ff6a65ff6965ff6665ff686765ff6665ff6665),
([w3,w4,w7,w13,w0,w5,w11],dL 0x34014,dS 0x1c120f1b1522282e20026e6b1f0105,dH 0x7170ff7001ff7301ff6a69ff726f69ff6a01ff717067ff6f67ff6eff01ff6d6bff6c6bff6b01ff6a69ff6867ff0201ff0201ff6665ff0201ff676501ff6665),
([w3,w4,w2,w1,w0,w12,w11],dL 0x0,dS 0xf1b151c1e6e276103022420282d0105,dH 0x7371ff7473ff7271ff6f6cff706cff6f6cff6e6bff6d6bff6d6bff6c6bff6968ff6a68ff6a68ff6968ff6968ff6665ff6765ff6665ff6665ff6665ff6665),
([w74,w4,w2,w1,w0,w12,w6],dL 0x0,dS 0x680d1a1c182761032302242028172d0105,dH 0x7372ff7574ff7372ff716dff6e6dff6e6dff706cff6f6cff6f6cff6e6d6cff6a69ff6b69ff6b69ff6a69ff6a69ff6865ff6765ff6665ff6665ff6665ff6665),
([w75,w3,w2,w1,w0,w5,w11],dL 0x0,dS 0xf1b151c1e6e03122d2e242820021f0105,dH 0x7574ff7574ff7372ff706fff716fff706fff6867ff6e67ff6867ff6867ff6665ff6d65ff6665ff6665ff6665ff6a69ff6c69ff6b69ff6a69ff6867ff6665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ptopC6x0 : levelOK ptopT ptopK ptopP 5 (ptopD5.map Prod.fst) ((ptopD6.drop (0*64)).take 64) = true := by decide +kernel
theorem ptopI6 : LevelN ptopR ptopT 6 ptopD6 := levelStep ptopB ptopW ptopQ ptopI5 (chunks 64 ptopD6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact ptopC6x0
  ))
set_option maxHeartbeats 0 in
noncomputable def ptopD7p0 : List StD := [
([w4,w2,w19,w1,w26,w5,w6],dL 0xd00c00b00a009008,dS 0x1c1b1a0f191817160d0c0b0a0908010304020706,dH 0x78777675ff746a05ff706a05ff736904ff6f6904ff700504ff726803ff716803ff700503ff6f0403ff0604ff0604ff6e0504ff6d650604ff6c04ff0601ff6b6601ff6a050301ff690401ff68660301ff6766650201),
([w29,w4,w2,w1,w26,w5,w6],dL 0x1201101000f00e00a,dS 0xe1b1a0f19181e0612080103020d1d040507,dH 0x76757473ff726903ff6c6903ff716b04ff706b04ff6c0403ff6f6a05ff6e6a05ff690503ff6a0504ff0604ff6d6504ff6c040301ff6b0504ff6a650504ff0401ff0401ff69660301ff02ff68660201ff67666501),
([w4,w2,w1,w26,w5,w27,w6],dL 0x15014011013,dS 0xf1613230c221b0e0d110421200302081f,dH 0x750402ff756f04ff740402ff6f0403ff700302ff6d0403ff730403ff720302ff710403ff706d03ff6f0402ff650302ff6e0402ff6d0302ff650302ff6c0401ff6b0301ff6a6601ff690301ff680301ff6766650201),
([w30,w3,w2,w1,w26,w5,w6],dL 0x1101a019018016017,dS 0x111a28180f0c1c2227120d030902262523212404,dH 0x78777472ff766904ff6e6904ff75746803ff73726803ff716904ff706b05ff6f6b05ff6e0504ff6d6b0503ff0605ff0605ff0601ff650605ff6c6b6505ff0501ff6a6601ff69660401ff68660301ff0201ff67666501),
([w3,w2,w1,w20,w26,w5,w6],dL 0x1401b01700b,dS 0x1c1b1a0f26212b181e0c120d2a0107032902041f,dH 0x78777675ff726d03ff726d03ff757302ff747302ff720302ff716901ff706901ff6d0301ff6f0201ff6c6501ff6e6501ff6d0301ff6c0201ff650401ff0401ff0401ff6b030201ff6a660201ff69686601ff67666501),
([w3,w2,w1,w26,w5,w6,w28],dL 0x1501201c00d,dS 0xf1c1a112712220d05170e01030c02041f,dH 0x750401ff730401ff74737204ff6e0301ff720401ff6e0401ff680301ff720403ff680403ff6f0301ff650301ff710401ff700401ff6f6e6501ff670301ff6d0201ff6c0402ff6b0402ff6a0201ff6968660302ff67666501),
([w14,w2,w19,w1,w0,w5,w6,w28],dL 0x1e00d,dS 0x1118171a05220d0c2433231f202d2801350206,dH 0x2ff746f01ff746eff7271ff777101ff6e01ff6d01ff766dff706dff7271ff7301ff7573ff74736eff727101ff706dff6f6502ff666501ff6e01ff6665ff6d01ff6cff6bff6968ff6a68ff6801ff6968ff67ff6665),
([w63,w14,w4,w2,w1,w0,w5,w6],dL 0x0,dS 0x1b180a0f11190620170e220d030c120237242d0105,dH 0x7976ff79766eff6f6eff786cff6d6cff6d6cff736aff6b6aff736aff776c6aff767568ff6968ff6f6eff6d6c68ff736aff7466ff6766ff6e66ff6d6c66ff736aff72ff7165ff70ff6f6e65ff6d6c65ff6b6a65ff696865ff676665),
([w17,w18,w14,w2,w1,w5,w6],dL 0x20036035,dS 0x183b0c1a270f1112330e1f2302032d2801173a0439372124052f22,dH 0x7c7a7976ff7f7e7972ff7d7c7672ff7b7a7973ff78777673ff75747372ff706f02ff716f02ff706f02ff706f02ff6e6503ff6d6503ff676503ff676503ff6c0302ff6b6601ff6a6601ff686601ff686601ff690201ff68676665),
([w14,w2,w1,w20,w0,w5,w27,w6],dL 0x1d014,dS 0xf24310e2b3b051e220d030c122a0120282d021f,dH 0x787201ff7873ff02ff746fff706fff706fff787773ff7701ff7675ff746fff7301ff726e02ff716e01ff706f6eff6dff6b65ff6501ff6c65ff6601ff6b65ff6501ff6867ff6aff6867ff6701ff69ff6867ff6665),
([w64,w14,w3,w2,w1,w0,w5,w6],dL 0x0,dS 0x1c18120e2f41281a401f0111370d2b0c0302271705203024,dH 0x7c75ff6f6eff6f6eff7b6cff776cff776cff6b6aff7a6aff736aff736aff6968ff797568ff786e68ff776cff736a68ff7666ff767566ff6e66ff746c66ff736a66ff72ff71ff7065ff6f6e65ff6d6c65ff6b6a65ff696865ff676665),
([w36,w3,w2,w41,w0,w5,w6],dL 0x5505204d054053,dS 0x2b0f111a221c180c031f0d2348283f05,dH 0x7372716fff7473726aff71706f6aff6e6802ff6d6802ff6c6802ff0504ff0504ff6b6a0504ff696802ff0301ff0301ff0301ff0301ff0301ff0301ff0301ff0301ff68660201ff676601ff6501),
([w37,w4,w40,w1,w0,w5,w6],dL 0x6106005905f05e001,dS 0x2b0f1b0d1a0e0a2206122e422820050b460102,dH 0x76757372ff77767570ff74737270ff0605ff0605ff71700605ff6f6503ff6e6503ff676503ff690302ff6b6a04ff6d6a04ff6c6a04ff6b6a04ff690403ff0402ff0402ff0402ff686602ff6766650302ff01),
([w3,w4,w2,w1,w112,w0,w5,w6],dL 0x68067,dS 0x1c604f0d3b12470f3720030c021f322d0105,dH 0x6801ff6f68ff767501ff7468ff0201ff73ff7268ff6b01ff6c6bff6c6bff6f68ff7101ff6a69ff7001ff6a69ff6f6d68ff6e01ff6e6dff6e6dff6c6bff6a69ff6802ff6701ff666502ff650201ff6665ff6665ff6665),
([w63,w50,w4,w2,w1,w0,w5,w6],dL 0x0,dS 0x1b0f2b180a282e192f0620241731220d030c1202382d0105,dH 0x7c7bff7a6dff6e6dff796bff6c6bff6c6bff7369ff6a69ff7369ff786b69ff7771ff7671ff6e6dff6c6bff7369ff7566ff6766ff74ff6c6b66ff7369ff727166ff7065ff6fff6e6d65ff6c6b65ff6a6965ff6865ff676665),
([w10,w3,w76,w2,w1,w0,w5,w6],dL 0x0,dS 0x5c2b11182712282e172d0f1a1c0d0c031f0224200501,dH 0x6f6eff7a7978ff6f6eff776bff6c6bff6c6bff7669ff7569ff6a69ff6a69ff7467ff7367ff6867ff6c6b67ff6a69ff7265ff7165ff6665ff6665ff6665ff6665ff70ff6f6eff6dff6c6bff6a69ff6867ff6665),
([w3,w4,w2,w113,w1,w0,w5,w6],dL 0xb,dS 0x3b0d0c03632a0f1a2232312f360502010628,dH 0x6f6cff706d6bff756bff7601ff6f01ff6b01ff706dff6f6cff756bff747301ff7168ff6c6801ff7168ff737268ff7168ff706dff6f6c65ff6e6b65ff6501ff01ff6501ff6d01ff6c01ff6b01ff6a67ff696701ff686766ff6501),
([w3,w4,w2,w114,w1,w0,w5,w6],dL 0x78,dS 0x2b182712321b11311a220d030c20021f192d0105,dH 0x7170ff786eff6f6eff776cff6d6cff6d6cff7301ff7170ff6f6eff6d6cff7669ff7569ff6a69ff6a69ff6a69ff747372ff7170ff6f6eff6d6cff6b01ff6a69ff6865ff6765ff6665ff6665ff6665ff6665ff6665),
([w10,w3,w4,w2,w77,w1,w5,w6],dL 0x63,dS 0x185c2b1b4e2712233128140506240f1a1c0c030265540d0401,dH 0x6e6dff7d6bff6c6bff7c7b7aff796dff766bff7869ff7769ff766b69ff6a69ff7470ff756dff6c6bff7470ff7470ff736501ff6d6501ff6c6501ff726501ff716501ff7001ff6fff6e6d67ff6c6b67ff6701ff6a6967ff6867ff676665),
([w3,w4,w2,w1,w0,w115,w6],dL 0x84083,dS 0x5b2b3b18593364232228321b311a2f0d030c022a01201724,dH 0x71700201ff7c7b716dff7b706f6dff7a79716bff79706f6bff746d6c6bff78716a69ff776f6a69ff746d6a69ff76756b69ff73727165ff73706f65ff746d6765ff736c6b65ff736a6965ff72716866ff706f6866ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w116,w1,w0,w5,w6],dL 0x0,dS 0x2b661b311a1812460c63272e282d0d2f36190201062024,dH 0x7877ff7b6cff6d6cff7673ff7673ff7673ff7a79ff7877ff6d6cff7673ff7169ff7569ff7469ff737269ff7169ff6f65ff7065ff6665ff6f65ff6f65ff6f65ff6a68ff6e68ff6d6c68ff6b68ff6a68ff696867ff6665),
([w51,w48,w2,w1,w0,w5,w6],dL 0x5d04b08e04900203c,dS 0x2b183b1a2a0f113325230c461f17312f0338280501,dH 0x7674736bff796a04ff6b6a0504ff78777369ff766b6905ff6a690403ff7574736dff726d6b05ff716a04ff706e6d69ff676506ff6b650605ff650601ff6f696765ff6e6d6765ff6c6601ff6b660501ff6a660401ff69660301ff0201ff68676665),
([w4,w40,w1,w0,w31,w5,w6],dL 0x2503e059097096,dS 0x2d4a3b0f1a1c0b4906122e012f2853200a0205,dH 0x757405ff750502ff776c02ff750502ff766b02ff03ff75746705ff73726967ff716c02ff706b02ff6f6501ff6e6501ff0201ff660201ff666501ff6a680403ff6d680403ff6c040302ff6b680302ff6a696867ff666501),
([w32,w3,w4,w40,w0,w5,w6],dL 0x9e06103400609d,dS 0x1a0f68181228322e31541f192d0d2f0220535d0c01,dH 0x79787371ff776b03ff6c6b03ff766a05ff756a05ff6a0503ff74736904ff72716904ff706b03ff6f6a0504ff6e6503ff6d6503ff6c6b6503ff6a050301ff69650403ff0301ff676601ff0201ff676601ff686601ff67666501),
([w3,w4,w40,w0,w5,w6,w21],dL 0x9d0a10250a006109f,dS 0xf2b0d1228535a2e31221f5d662d2f02200124,dH 0x770604ff726c06ff6f6b0504ff6e6904ff766904ff756904ff6d6803ff710403ff746803ff680403ff73726c65ff716b04ff706f6502ff6e6904ff6d680302ff6c660201ff6b0401ff6a6601ff690401ff68660301ff6766650201),
([w9,w68,w3,w4,w1,w0,w5,w6],dL 0x0,dS 0x520d1c180c282e172d120f1b1a222303242005011f02,dH 0x706fff706fff7a7978ff776bff766bff6c6bff7569ff7469ff6a69ff6c6b69ff7367ff7267ff6867ff6867ff6867ff706f65ff7165ff6665ff6665ff6665ff6665ff706fff6eff6dff6c6bff6a69ff6867ff6665),
([w15,w48,w2,w1,w0,w5,w6],dL 0x9a0180af04b0a703f03c,dS 0x1a0f3b232b11121f31530c06174d2f0238280501,dH 0x7877736bff746a03ff6b6a0403ff76736e0706ff75706b04ff746a03ff736d6902ff726b690402ff6a690302ff716e6902ff676505ff70650504ff650501ff6f6e6765ff6d696702ff6c6601ff6b660401ff6a660301ff02ff69660201ff68676665),
([w15,w4,w78,w1,w0,w5,w6],dL 0x660a709b0020b007d,dS 0x1a2349121f320f2e310e24540d530c06173d010b280520,dH 0x7b767572ff796f05ff796f05ff0604ff7a6d04ff796f6d0504ff6c6902ff786902ff690201ff776902ff76756765ff74737265ff71706f65ff6e6d6765ff6c6902ff6b6601ff6a6601ff686601ff0301ff69660201ff68676665),
([w3,w4,w2,w117,w1,w0,w5,w6],dL 0xb007d,dS 0x3b6d4d0f335e1a2832312f5d022024,dH 0x6d6aff706b69ff6d6a69ff736b68ff6d6a68ff726968ff706bff716aff6901ff6802ff7002ff6f02ff6e02ff6802ff0201ff6c65ff6d6a65ff6665ff6c65ff6665ff6502ff6b01ff6a01ff6901ff6801ff0201ff6701ff6665),
([w15,w3,w4,w2,w1,w0,w12,w6],dL 0xb00b2,dS 0x60335f230c6c0124660f4d1a2f0d0302282005,dH 0x6d6cff6f6e6aff6b6aff6f6eff766cff776aff6e02ff7602ff7502ff7402ff6766ff7066ff7066ff6766ff6602ff6f6eff6d6cff6b6aff737271ff716802ff7066ff6f6eff6d6cff6b6aff69ff680201ff6766ff65),
([w15,w3,w4,w2,w1,w0,w52,w6],dL 0xb00b4,dS 0x2b1c590222230c6c0124661b4d1a2f0d0312282005,dH 0x6d6cff796aff6b6aff6f6eff786cff756aff7702ff766802ff7502ff7402ff6766ff6766ff7066ff6766ff6602ff6f6eff6d6cff6b6aff737271ff716802ff7066ff6f6eff6d6cff6b6aff69ff680201ff6766ff65),
([w9,w3,w4,w2,w1,w79,w5,w6],dL 0x58,dS 0x52180c121c32310f1b1a220d23031f0224200501,dH 0x7170ff71706dff78726dff776bff766bff6c6bff717069ff7569ff6a69ff6a69ff737067ff747267ff6867ff6c6b67ff6a69ff7301ff7201ff666501ff6b01ff6901ff6701ff7170ff6fff6e6d01ff6c6bff6a69ff6867ff6665),
([w53,w3,w4,w2,w0,w5,w11],dL 0x820490c3,dS 0x690f123368320c2e311524222b2002281f6e0301,dH 0x777203ff73726d6cff78706f6cff77726a68ff76756f68ff746c6a68ff73726b69ff71706f69ff6e6d6c69ff6b6a6968ff0201ff0201ff0201ff0201ff0201ff0201ff0201ff0201ff0201ff676601ff6501),
([w10,w80,w3,w2,w1,w0,w5,w6],dL 0x0,dS 0x5c2b1b182712172d282e0f1a1c0d0c031f0205012420,dH 0x6f6eff7a7978ff6f6eff776bff6c6bff6c6bff7669ff7569ff6a69ff6a69ff7467ff7367ff6867ff6867ff6867ff7265ff7165ff6665ff6c6b65ff6a69ff6665ff70ff6f6eff6dff6c6bff6a69ff6867ff6665),
([w118,w3,w4,w2,w1,w0,w6],dL 0xca084,dS 0x2b5b3b27595d3224220c1b250d1803331f02282031171a01,dH 0x7c7b7270ff7a726f6eff7473706eff7978726bff71706c6bff776e6c6bff76726a69ff75747069ff736e6a69ff6c6b6a69ff676501ff676501ff676501ff676501ff676501ff72660201ff71706866ff6f6e6866ff6d6c6b66ff6a696866ff68676665),
([w24,w3,w4,w2,w1,w0,w12,w6],dL 0x0,dS 0x1c181b23280d040c01670b244f0f4e1a2f48037402422005,dH 0x6e6dff7a776fff7c6dff7b6aff756aff6b6aff7a6f68ff6968ff6968ff796a68ff7866ff6766ff6766ff7866ff7866ff706fff6e6dff777674ff75746aff7372ff7166ff706fff6e6dff6cff6b6aff6968ff6766ff65),
([w24,w3,w4,w2,w1,w0,w52,w6],dL 0x0,dS 0x1c1864280d040c012a24731b4e1a2f48034712422005,dH 0x6e6dff706fff7a6dff796aff746aff6b6aff6968ff6968ff6968ff7868ff7766ff776d66ff6766ff6b6a66ff6968ff706fff6e6dff767573ff74736aff7268ff7166ff706fff6e6dff6cff6b6aff6968ff6766ff65),
([w54,w48,w2,w1,w0,w5,w6],dL 0x420d404903c03f,dS 0x1c0f2b0d183b27111a2d281f172f030c021238200524,dH 0x7a797372ff786d04ff776d04ff7675736bff726c6b03ff6d6c0403ff74736901ff726a6901ff6d690401ff6f6b6901ff706505ff716505ff670502ff706c6b65ff706f6901ff6e6602ff01ff6d660402ff6c6b660302ff6a696601ff68676665),
([w81,w3,w4,w1,w0,w5,w6,w21],dL 0x870dd,dS 0xf222b033b131c1a6e182e242820172d2712021f0501,dH 0x7aff730201ff7473ff7978ff797876ff7473ff77ff767571ff747371ff7271ff6e6dff6e6dff706dff6f6dff6e6dff6665ff6c65ff6b65ff6665ff6665ff6665ff6867ff6a67ff6967ff6867ff6867ff6867ff6665),
([w3,w4,w2,w1,w38,w31,w5,w6],dL 0x66010012025,dS 0x1b321c494a1827122228201f1731012f0309023805,dH 0x6c01ff797871ff777101ff7601ff756aff02ff740201ff6c6902ff7102ff01ff7301ff7267ff710401ff6e67ff6702ff7001ff0302ff0302ff6a02ff706f69ff6e67ff6d65ff6c01ff6bff6a6501ff696501ff686765ff6665),
([w3,w4,w2,w1,w0,w119,w5,w6],dL 0x86,dS 0x492f223b131c1a036e1827122e242820021f172d0105,dH 0x7574ff7701ff7574ff7a7877ff7574ff7978ff777671ff757471ff7301ff7271ff7069ff6f69ff6a69ff6a69ff6a69ff6c6bff6e6bff6c6bff6d6bff6c6bff6a69ff6865ff6765ff6665ff6665ff6665ff6665ff6665),
([w120,w3,w4,w2,w1,w0,w6],dL 0x0,dS 0x3b27235228322f0c0f1b2b0d1803331f02242031171a01,dH 0x73727170ff7b726f6eff7471706eff7a73726bff71706c6bff796e6c6bff77767269ff78706a69ff77746e69ff776c6b69ff76726765ff75706765ff746e6765ff6c6b6765ff6a696765ff73726866ff71706866ff6f6e6866ff6d6c6b66ff6a696866ff68676665),
([w18,w3,w4,w2,w1,w38,w5,w6],dL 0x120ed,dS 0x491c0c27121a322d392f011b7b69227a031f02242005,dH 0x7975ff7a716fff797571ff6f6a01ff796a01ff786a01ff7768ff7668ff6968ff6801ff6f6602ff756602ff716602ff6601ff6968ff746fff7370ff727170ff7001ff6968ff6766ff6f6e6cff6d6cff6c01ff6c6b6aff6968ff6766ff65),
([w3,w4,w2,w1,w121,w0,w5,w6],dL 0xf0,dS 0x22181e12320f311c0e2f0d010323021f062824,dH 0x7372ff73726dff6e6dff7372ff7001ff776dff766aff756aff6b6aff6b6aff737268ff7468ff6968ff6968ff6968ff6665ff706501ff6665ff6665ff6665ff6665ff7372ff71706fff6e6dff6c01ff6b6aff696867ff6665),
([w122,w3,w4,w2,w1,w0,w5,w6],dL 0xf1,dS 0x180c4c2e32312d0e2f1b0f1a0d2203231f02202401,dH 0x706fff706f6cff6d6cff796aff786aff6b6aff6f01ff7701ff6c01ff6a01ff756f66ff767466ff6766ff6b6a66ff6601ff756fff747372ff716cff6b6aff696801ff6766ff706fff6e01ff6d6cff6b6aff696801ff6766ff6501),
([w3,w4,w7,w2,w1,w82,w5,w6],dL 0xcd,dS 0x1b0f680d180c27337d0323022b1c60251f3728192d052f04227c012024,dH 0x818074ff7f6bff7e6bff7d77ff7c7774ff7c776bff7b76ff7a74ff79766bff787776ff7569ff747369ff6901ff7269ff71ff6f65ff7065ff7065ff6f65ff6f65ff6665ff6e67ff6d67ff6c6b67ff6a67ff6a67ff696867ff6665),
([w3,w4,w7,w2,w1,w0,w83,w6],dL 0xf808907d084,dS 0x1a18330d0f1b2223031f28242014311917,dH 0x7103ff7170ff756703ff746dff6e6703ff6e6dff7003ff7367ff7203ff6d03ff717004ff670403ff6fff6e6dff6cff6b69ff6a69ff6a69ff6b69ff6b69ff6a69ff686502ff6702ff666502ff666502ff666502ff650201ff6665),
([w3,w2,w41,w0,w33,w5,w6],dL 0x2303e04d0fb0fa,dS 0x55180f1b331a3f5423172d2822030c0147051f,dH 0x737205ff716c02ff730502ff776b02ff730502ff03ff766901ff690501ff0201ff6a0201ff75746765ff73726505ff716c02ff706b02ff6f6901ff6e660403ff6d660403ff6c040302ff6b680302ff6a6901ff68676665),
([w34,w3,w4,w41,w0,w5,w6],dL 0x101055031004100,dS 0x1a0f5f18302217322d3149020c6b2847051f01,dH 0x7776706eff726d03ff756d03ff746b05ff6c6b05ff6c0503ff736903ff736903ff726d6903ff6c0501ff71706504ff6f6e6504ff6d650403ff6c6b0504ff69650403ff0301ff0301ff0201ff686601ff6a696601ff68676665),
([w3,w4,w41,w0,w5,w22,w6],dL 0x100104004023103055102,dS 0x2b0d18306b57221732471f2d4c052f030c0128,dH 0x6e6d07ff6f6b0604ff0504ff776904ff716904ff766904ff756703ff686703ff670403ff680403ff746501ff73650201ff720401ff710401ff680301ff706f6602ff6e6d6a66ff6c6b6602ff6a696602ff68670302ff66650201),
([w10,w69,w3,w4,w2,w0,w5,w6],dL 0x0,dS 0x5c2b1b2712282e172d180f1a1c0d1f02242005010c03,dH 0x6f6eff7a7978ff6f6eff776bff766bff6c6bff7569ff7469ff6a69ff6c6bff7367ff7267ff6867ff6867ff6867ff7165ff6665ff6665ff6c6b65ff6665ff6665ff70ff6f6eff6dff6c6bff6a69ff6867ff6665),
([w49,w16,w2,w1,w0,w5,w6],dL 0xfd00e04c10a04803003d051,dS 0x1a0f13330e23593722172d0d030c471f01420524,dH 0x78777206ff726d0605ff706d05ff76726b0604ff746c6b04ff706d05ff0807ff7574690807ff706d05ff736b6a04ff72650602ff716502ff70650502ff650402ff0302ff6f6601ff6e6601ff6d686601ff6c6b6866ff6a696866ff68676665),
([w3,w16,w2,w84,w0,w5,w6],dL 0x11210a0fe114030115,dS 0x185423442e17320f2d311a4922030c471f01200524,dH 0x7372706fff6e6d05ff786d05ff796b03ff6c6b03ff780501ff0604ff0604ff786d690504ff776b03ff766501ff756501ff676501ff0301ff0201ff74737266ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w123,w0,w5,w6],dL 0x114115,dS 0x2b593b1a6d2a3381323122036b1f172d350105,dH 0x746eff776dff746e6dff766fff746eff6d01ff7502ff7402ff736c02ff0201ff726aff716e6aff706d6aff6a02ff6a02ff6f01ff6e01ff6d01ff0201ff6c01ff6b6aff6965ff6865ff6665ff6765ff6665ff6665ff6665),
([w3,w16,w4,w2,w1,w0,w5,w11],dL 0x114118,dS 0x3b1b68281f80590f5715222b0302202d0105,dH 0x706fff6c6bff6e6d6bff7602ff6d02ff7402ff756fff6e6dff746bff7202ff706fff6e6dff6c6bff7302ff737271ff706fff6e6dff6c6bff6a0201ff69ff68ff6665ff6765ff6665ff6665ff6665ff6665ff6665),
([w3,w16,w4,w2,w1,w0,w5,w55],dL 0x11411c,dS 0x131b281f80590f571c220d0c02202d0105,dH 0x706fff706f6bff6c6bff756a02ff756a02ff6b02ff746fff6e6dff6c6bff7202ff706fff6e6dff6c6bff7302ff737271ff706fff6e6dff6c6bff6a0201ff69ff68ff6665ff6765ff6665ff6665ff6665ff6665ff6665),
([w10,w3,w4,w2,w85,w1,w5,w6],dL 0x11d,dS 0x185c27123231172d0f1a1c0c030d2b1f0224200501,dH 0x706fff796dff6e6dff78756bff706f6bff6e6d6bff7769ff7669ff6a69ff6a69ff7501ff7401ff6d01ff686701ff6901ff7365ff7265ff6665ff6665ff6665ff6501ff71ff706fff6e6dff6c6b01ff6a69ff6867ff6665),
([w56,w3,w4,w1,w0,w12,w6],dL 0x8904712b,dS 0x68183b6017320f2d311a052f0d030c2802356101,dH 0x706f03ff7873726cff706f6d6cff7776726aff706f6b6aff756c6b6aff0201ff0201ff0201ff0201ff74737265ff71706f65ff6e6d6c65ff6b6a6765ff0201ff0201ff0201ff0201ff0201ff6901ff68676665),
([w9,w86,w4,w2,w1,w0,w5,w6],dL 0x0,dS 0x520d1c180c1230172d0f1b1a2223031f0224280501,dH 0x706fff706fff797877ff766bff756bff6c6bff706f69ff7469ff6a69ff6a69ff6867ff7367ff6867ff6867ff6867ff7265ff7165ff6665ff6665ff6665ff6665ff706fff6eff6dff6c6bff6a69ff6867ff6665),
([w124,w3,w4,w2,w1,w0,w5],dL 0x132131,dS 0x4e4d336423312f052a371c0d223b0c0312022e28322d0f01,dH 0x7c7202ff7b7202ff71706e6dff7a7202ff7471706bff79786d6bff6a0201ff736901ff6a6901ff6a6901ff777202ff76757065ff756e6d65ff75746b65ff736901ff72660201ff71706866ff6f6e6d66ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w125,w0,w5,w6],dL 0x13f13e,dS 0x1b7b4e2b1853122a28312220030c021f2d170105,dH 0x6f01ff787701ff766f6eff0201ff766fff75ff7401ff6c6bff6c6bff7301ff7101ff7269ff6a69ff7169ff6a69ff7001ff6f02ff6e02ff6d0201ff6c6bff6a69ff6765ff6865ff6665ff6765ff6665ff6665ff6665),
([w9,w87,w4,w2,w1,w0,w5,w6],dL 0x0,dS 0x520d0e180c1230172d0f1b1a222303060224280501,dH 0x706fff706fff797877ff766bff756bff6c6bff6a69ff7469ff6a69ff6c6b69ff6867ff7367ff6867ff6867ff6867ff7265ff7165ff6665ff6665ff6665ff6665ff706fff6eff6dff6c6bff6a69ff6867ff6665),
([w64,w57,w3,w2,w1,w0,w5,w6],dL 0x0,dS 0x181c12172d281a22401f010532370d2b0c03022742203024,dH 0x7b76ff6e6dff6e6dff7c6bff7b766bff6e6d6bff6a69ff7a69ff7369ff7369ff7971ff7871ff72716dff7271ff7271ff7766ff777666ff75ff746b66ff736966ff727166ff70ff6f65ff6e6d65ff6c6b65ff6a6965ff6865ff676665),
([w3,w4,w2,w1,w126,w0,w5,w6],dL 0x0,dS 0x320f571c2b181e2a1285300d2203403f28172d0105,dH 0x7978ff756dff6e6dff7978ff7776ff756dff746cff736cff6e6d6cff736cff7271ff7271ff6e6dff7271ff71706cff6a69ff6f69ff6e6d69ff6a69ff6c6b69ff6a69ff6865ff6765ff6665ff6665ff6665ff6665ff6665)]
set_option maxHeartbeats 0 in
noncomputable def ptopD7p1 : List StD := [
([w9,w3,w4,w2,w1,w88,w5,w6],dL 0x13b,dS 0x5b52181e0c121c0d28172d0f1b1a036d1f022b21200501,dH 0x706fff7b6fff7a7574ff796dff786dff77746dff706f6aff766aff6b6aff6b6aff7367ff756701ff746701ff736701ff6b01ff7265ff7165ff6665ff6665ff6665ff6601ff706f69ff6eff6901ff6d6c69ff6b6a69ff696867ff6665),
([w3,w4,w2,w1,w0,w5,w127],dL 0x131151,dS 0x4e3b4d12338222320f2d311c2f0d030c021f01280537,dH 0x726f0201ff73726e6dff7a6f6e6dff79726c6bff786f6c6bff746d6c6bff77737269ff77766f69ff746d6a69ff756b6a69ff73726765ff706f6765ff746d6765ff6c6b6765ff6a696765ff73727166ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w58,w49,w2,w1,w0,w5,w6],dL 0x5604c15604703d,dS 0x3b1a0d0f1233232d480c323722021f42012405,dH 0x76746d04ff6d6b0403ff756b03ff776e6d04ff76726f6eff756b03ff746d6904ff73726902ff6b6a0302ff716e6a69ff6d650504ff706505ff670501ff6f6e6765ff6a696765ff6d660401ff6c6601ff6b660301ff02ff6a69660201ff68676665),
([w3,w25,w4,w2,w1,w0,w5,w11],dL 0x0,dS 0x1b1c122b2128201f5b0f56152288034602242d053801,dH 0x7271ff7a71ff79776fff6d6cff796f6cff6d6cff736aff786aff6b6aff736aff7271ff706fff777674ff75746cff736aff7271ff706fff6eff6d6cff6b6aff69ff6665ff6865ff6665ff6665ff6665ff6765ff6665),
([w3,w25,w4,w2,w1,w0,w5,w55],dL 0x0,dS 0x1b1312200d211f5b0f721c22530c4602242d053801,dH 0x7271ff797571ff706fff786cff786f6cff786cff736aff776aff6b6aff736aff7271ff706fff767574ff6d6cff736aff7271ff706fff6eff6d6cff6b6aff69ff6665ff6865ff6665ff6665ff6665ff6765ff6665),
([w59,w49,w2,w1,w0,w5,w6],dL 0x4516504804703d,dS 0x1b1a2b0d18270f123323172d0c372203021f42012405,dH 0x7a797472ff786c04ff776c04ff76746b03ff726e6b03ff6c6b0403ff75746902ff73726902ff6c6a0402ff716b6a03ff706505ff6f6505ff670501ff6e6b6703ff6a696765ff02ff6d6601ff6c660401ff6b660301ff6a69660201ff68676665),
([w89,w3,w4,w2,w0,w5,w22,w6],dL 0x13a16e,dS 0x1a2f1b0f02331274220d302428172d1823030c0105,dH 0x760201ff7776ff79ff777670ff7870ff7170ff777673ff75ff747372ff7170ff6e6dff6e6dff6f6dff6e6dff6e6dff6c65ff6665ff6b65ff6665ff6665ff6665ff6a67ff6867ff6867ff6867ff6967ff6867ff6665),
([w3,w4,w2,w1,w39,w33,w5,w6],dL 0x11202301a011,dS 0x1b1c55180c542f3231200302220105,dH 0x6c03ff736d03ff726d6bff7167ff6e03ff01ff7069ff6f03ff6d04ff6e67ff6c6801ff6b0301ff6d01ff03ff696801ff6c01ff6b01ff6aff6701ff6901ff6803ff0201ff0201ff0201ff676501ff6665ff6665ff6665),
([w3,w4,w2,w1,w0,w128,w5,w6],dL 0x14d,dS 0x54222f180c1b0f331c0261122303372428172d0105,dH 0x7473ff7473ff7101ff7473ff797771ff7877ff766cff756cff6d6cff6d6cff74736eff727101ff7001ff6f6eff6d6cff6a69ff6b69ff6a69ff6a69ff6a69ff6a69ff6865ff6765ff6665ff6665ff6665ff6665ff6665),
([w129,w3,w4,w2,w1,w0,w5],dL 0x0,dS 0x3323282d31491f371a1c0d223b0c0312022e2032050f01,dH 0x73727170ff73726e6dff71706e6dff7b726c6bff7571706bff7a756d6bff77726a69ff74717069ff796e6d69ff79756b69ff78777265ff76706765ff6e6d6765ff756b6765ff74696765ff73726866ff71706866ff6f6e6d66ff6c6b6866ff6a696866ff68676665),
([w17,w3,w4,w2,w1,w39,w5,w6],dL 0x1117e,dS 0x54181b1f2031280f22681c8e0c032f8d02240501,dH 0x7671ff767170ff78706eff776bff6c6bff6c6bff766801ff6e6801ff756801ff6b6801ff747202ff7302ff7002ff6b02ff7201ff716502ff6e6502ff706502ff6665ff6601ff6665ff6f6aff6e6d6aff6a01ff6c6b6aff6a6968ff67ff6665),
([w3,w4,w2,w8,w1,w0,w5,w90],dL 0x181082115131,dS 0x1b1e0f1a0d0c122031220328021f2d0105,dH 0x7203ff7573ff726d6cff74736bff6d6b03ff6c03ff730403ff726dff71ff70ff6968ff6f68ff6968ff6968ff6968ff6e6a02ff6d02ff6c02ff6b6a02ff6a0201ff6968ff6665ff6765ff6665ff6665ff6665ff6665ff6665),
([w130,w3,w4,w2,w1,w0,w5,w6],dL 0x185,dS 0x2b5a271232281131172d0f1c1a220d0c03021f200105,dH 0x6f6eff7a6cff6d6cff7901ff6e01ff6c01ff7868ff7768ff6968ff6801ff767574ff736eff6d6cff6b6a01ff6968ff7265ff7165ff6665ff6501ff6665ff6665ff7001ff6f6eff6d6cff6b6a01ff6968ff6701ff6665),
([w3,w4,w2,w8,w1,w91,w5,w6],dL 0x138,dS 0x2b693b036d1b901a1c0c122a26242228208f0d021f2d170105,dH 0x7675ff7d6fff7c6fff7b78ff7675ff7a796fff78776bff76756bff6b01ff74ff7269ff7369ff726f69ff6a69ff6a69ff6e6dff716dff706f6dff6e6dff6d6c6bff6a69ff6765ff6865ff6765ff6665ff6665ff6665ff6665),
([w42,w4,w7,w1,w0,w5,w6],dL 0x3419002118e0030b007d,dS 0x682f3b1a23611f320f2e310e540d28530c4617120601200524,dH 0x7a767572ff7d7005ff7c7005ff7b756d0706ff7a79726dff700504ff6c6902ff786902ff0302ff776902ff76756f65ff74737265ff71706765ff6f6e6d65ff6c6902ff6b6601ff6a6601ff686601ff680201ff69660201ff68676665),
([w42,w4,w2,w8,w0,w5,w6],dL 0x8202118f06d0b7,dS 0x1a690d613323320f2e310e222b530c4628171e0601200524,dH 0x7c767505ff717004ff7b7004ff6e0502ff776e02ff7a0402ff76756d69ff79787269ff700403ff776e02ff76756c65ff74737265ff71706765ff6f6e6502ff6d6c6965ff6b6601ff6a6601ff686601ff686601ff69686601ff68676665),
([w60,w42,w4,w2,w0,w5,w6],dL 0x340bb0bd06d,dS 0x61330f32310e0d46172d243b221f065330205d050c01,dH 0x787702ff770402ff746e04ff787702ff7a79756cff746e04ff787702ff76756a69ff74706e69ff736c6a69ff720302ff716503ff676503ff670301ff70696765ff6f02ff0201ff6e660201ff6d6c6866ff6b6a6966ff68676665),
([w3,w43,w7,w1,w0,w5,w6],dL 0x3b19708900311e136,dS 0x686e3b27126b17320f2d311a2f0d480c471f01020524,dH 0x7372706fff7a6d06ff6e6d06ff7978726bff706f6c04ff6d0605ff6a6901ff690401ff0301ff6a6901ff776502ff766502ff676502ff650201ff756901ff74737266ff71706f66ff6e6d6866ff6c6b6866ff6a696601ff68676665),
([w61,w3,w43,w1,w0,w5,w6],dL 0x3112108b136,dS 0x2b6e3b222817320f1a312f4824330d230c6b201247011f05,dH 0x747302ff7c6e04ff6e0402ff7b7a756cff747302ff796e04ff786903ff690302ff706903ff690301ff77767565ff747302ff726e6765ff716c6765ff70696765ff0201ff6f02ff6e660201ff6d6c6866ff6b6a6966ff68676665),
([w3,w43,w2,w8,w0,w5,w6],dL 0x3119903b198114115,dS 0x696e0d3323181e6b17320f2d311a4922480c471f01030524,dH 0x7372706fff6e6d04ff7c6d04ff7b6b02ff6c6b02ff7a0402ff0605ff796f690605ff6d0403ff786b02ff776501ff766501ff676501ff6b650201ff75696765ff74737266ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w4,w72,w1,w13,w0,w5,w6],dL 0x4909c05e,dS 0x492f1203172d28320f2e311a24540d0206200a0105,dH 0x72716f6eff7972716bff786f6e6bff6a6902ff776902ff6a6902ff0302ff0302ff0302ff7602ff756501ff746501ff666501ff0201ff660201ff73727168ff706f6e68ff6d6c6b68ff6a6902ff68670302ff666501),
([w3,w4,w1,w13,w0,w12,w6],dL 0x11908901e04719e0b2,dS 0x602817320f2d311a2f0d02615d2301200524,dH 0x700605ff737206ff6f0501ff730601ff700501ff6c6b01ff72690602ff700502ff766902ff03ff75737265ff706f6765ff6d676503ff6b0401ff69650302ff74737266ff71706f66ff6e6d6866ff6c6b01ff6a696866ff68676665),
([w3,w4,w7,w8,w13,w0,w5,w6],dL 0x3100d034014,dS 0x1b1c1812021a0d0f2220236b1f0105,dH 0x736cff7301ff7201ff716f6cff706f6eff6f01ff6901ff6e01ff6dff03ff6c03ff6703ff6bff01ff6701ff0403ff0403ff6a01ff0403ff690301ff6867ff0201ff0201ff6665ff0201ff6665ff676501ff6665),
([w3,w4,w7,w8,w13,w5,w6],dL 0x15819f199090117,dS 0x1a0f1812680c692a282e542217322d31022f0d491f01200524,dH 0x7d7c706eff7b6d03ff7a6d03ff796b04ff6c6b04ff780403ff6a6901ff776901ff760301ff0301ff75706505ff746e6505ff6d0503ff736b6504ff726901ff71706602ff6f6e6602ff6d0302ff6c6b6866ff6a696601ff68676665),
([w3,w2,w73,w13,w0,w5,w6],dL 0x4715d0490ff,dS 0x2b1b541c182e28170f2d1a012203412023051f,dH 0x76746f6dff77766f6bff75746d6bff736901ff6a6901ff6a6901ff716703ff726703ff686703ff0301ff0401ff0401ff0401ff02ff710301ff706f6602ff6e6d6602ff6c6b6602ff6a690201ff68670302ff66650201),
([w3,w4,w2,w13,w0,w5,w11],dL 0x8207c01d0491a3,dS 0x6828320f2e3115222b6e6b2d031f01200524,dH 0x740504ff747305ff717004ff740501ff710401ff6d6a01ff740501ff70690401ff766901ff02ff75747365ff72717065ff6f6e6765ff6d6a01ff6c6901ff68660302ff6b660302ff68660302ff6a030201ff69660201ff68676665),
([w131,w3,w4,w2,w1,w0,w5],dL 0x1b21b1,dS 0x4e4d22312f241c0d253b0c03121f202832010f05,dH 0x787202ff777202ff76706e6dff6c0201ff6c6b01ff6c6b01ff757202ff76737069ff6e6d6a69ff6c6b01ff757202ff74706765ff6e6d6765ff6c6b01ff73696765ff72660201ff71706866ff6f6e6d66ff6c6b6866ff6a696866ff68676665),
([w35,w3,w4,w1,w39,w0,w5,w6],dL 0x1b407b,dS 0x1b0f682f1c8e640d180c032e24172d1f2761022320280105,dH 0x7c7b78ff7a79ff79787702ff766dff6d02ff75ff7472ff7372ff7372ff73726dff6867ff7167ff7067ff7067ff6867ff6f65ff6e65ff6665ff6d6501ff6665ff6665ff6c6aff6b6aff6b6aff6b6aff69ff6867ff6665),
([w132,w3,w4,w2,w1,w0,w6],dL 0x1ba0b4,dS 0x5b3b642217322f2a241b2b0d180c332702282031051a01,dH 0x7b727170ff7a726f6eff71706f6eff6c6b01ff746b01ff796b01ff76726a69ff78737069ff6f6e6a69ff746b01ff77767265ff75706765ff6f6e6765ff746b01ff73696765ff72660201ff71706866ff6f6e6866ff6d6c6b66ff6a696866ff68676665),
([w23,w3,w4,w2,w38,w0,w5,w6],dL 0x1bb14c,dS 0x221b7b1a1c820d122a022e2423172d1e6e031f28200501,dH 0x7877ff7b7a7902ff7877ff6f02ff766fff75ff7372ff7472ff7372ff73726fff6867ff7167ff7067ff6f6701ff6867ff6e65ff6d65ff6665ff6665ff6665ff6665ff6b6aff6c6aff6b6aff6b6aff69ff6867ff6665),
([w10,w4,w2,w72,w1,w0,w5,w6],dL 0x0,dS 0x96491b18172d120a282e060f1a1c0d0c03050165022420,dH 0x6f6eff7b7a79ff6f6eff786bff6c6bff6c6bff7769ff7669ff6a69ff6a69ff7167ff7567ff6867ff746b67ff6a69ff7365ff7265ff6665ff6c6b65ff6a69ff7167ff70ff6f6eff6dff6c6bff6a69ff6867ff6665),
([w9,w70,w4,w2,w1,w0,w5,w6],dL 0x0,dS 0x520d1c180c12282e172d0f1b1a2223031f0224200501,dH 0x706fff706fff7a7978ff776bff766bff6c6bff706f69ff7569ff6a69ff6a69ff7467ff7367ff6867ff6c6b67ff6a69ff7265ff7165ff6665ff6665ff6665ff6665ff706fff6eff6dff6c6bff6a69ff6867ff6665),
([w92,w3,w4,w2,w1,w0,w5],dL 0x1c61b1,dS 0x4e4d645428312f2a051c0d2b3b0c0312022420322d0f01,dH 0x7b7202ff7a7202ff71706e6dff6c0201ff746b01ff796b01ff767202ff78706a69ff776e6d69ff746b01ff767202ff75737065ff736e6d65ff746b01ff736a6965ff72660201ff71706866ff6f6e6d66ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w8,w1,w0,w12,w6],dL 0x1190b20cc00d,dS 0x1b1a0f3302602028172d0105,dH 0x6d04ff700401ff6d01ff6e02ff6d02ff0201ff6e04ff6f6d03ff02ff01ff6e01ff6d01ff6b02ff6c01ff0301ff0201ff0201ff6b02ff6a69ff690201ff6a69ff6865ff6765ff6665ff6665ff6665ff6665ff6665),
([w3,w4,w2,w133,w1,w0,w12,w6],dL 0x1191c8089,dS 0x48033b0f1a0d2f330224302028173d0105,dH 0x6e03ff73726fff6f6e01ff7372ff7401ff75746fff7372ff71ff706fff01ff0201ff6e02ff0201ff0201ff6d0201ff6a69ff6b69ff6c69ff6a69ff6b69ff6a69ff6865ff6765ff6665ff6665ff6765ff6665ff6665),
([w3,w4,w2,w1,w39,w0,w12,w6],dL 0xf604b,dS 0x1c2f1a3b1b610323022420280f2d0105,dH 0x740201ff7068ff7301ff7068ff72ff01ff7168ff6e01ff6e6dff6e6dff706c68ff6c01ff6f6cff6f6cff6e6d6cff6a6968ff6901ff6b69ff6b69ff6a69ff6a69ff686501ff6765ff6665ff6501ff6665ff6665ff6665),
([w10,w3,w4,w2,w1,w0,w12,w6],dL 0x0,dS 0x97681b18272328172d0f1a1c0d0c03610224200501,dH 0x6f6eff797877ff6f6eff766bff6c6bff6c6bff7569ff6a69ff6a69ff746b69ff7367ff6867ff6867ff7367ff7367ff7265ff7165ff6665ff6665ff6665ff6665ff70ff6f6eff6dff6c6bff6a69ff6867ff6665),
([w3,w4,w2,w1,w0,w134,w12],dL 0xf61190891c904b0281c5,dS 0x1c3b6056542815320f2f0d030c026101200524,dH 0x770201ff0702ff706f01ff6c0602ff766f01ff756d6c6bff6a0402ff050401ff0504ff0504ff747102ff706f01ff736d6765ff726c6b65ff690504ff71660302ff706f6601ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w92,w3,w4,w2,w1,w0,w12],dL 0x891b11c5,dS 0x4e4d605428311c61050d2f3b0c0312022420322d0f01,dH 0x7a7403ff797403ff78706e6dff6c6b0302ff0302ff0302ff757403ff77706a69ff766e6d69ff6b0302ff75746765ff72717065ff726e6d65ff73726b65ff726a6965ff01ff71706866ff6f6e6d66ff6c6b6866ff6a696866ff68676665),
([w3,w4,w7,w2,w1,w0,w5,w11],dL 0x7c11800b014,dS 0x1c3b68030f1b152e2824200105,dH 0x6c04ff6c01ff710401ff7001ff6b01ff6f02ff6c02ff6b02ff0201ff6e01ff6d6c03ff6b04ff02ff0301ff01ff6967ff6a67ff6701ff6901ff6902ff6867ff0201ff0201ff666502ff6665ff6665ff650201ff6665),
([w3,w4,w7,w2,w1,w0,w5,w55],dL 0x1ca08900b014,dS 0xd0f1b1c0c822e2824200105,dH 0x403ff6e01ff0403ff6b04ff040301ff706b02ff6e02ff6d0402ff0201ff6c0301ff6f6eff6d0403ff02ff6c6b01ff01ff6967ff6a67ff6701ff6901ff6902ff6867ff0201ff0201ff666502ff6665ff6665ff650201ff6665),
([w3,w4,w2,w1,w0,w135,w5,w6],dL 0x0,dS 0x6a1b1a1c2b5f25221e6e032a122e3f242820021f172d0105,dH 0x7a79ff7c7bff7a79ff7875ff7775ff7675ff7372ff7472ff7372ff7372ff7169ff7069ff6a69ff6a69ff6a69ff6c6bff6f6bff6e6bff6d6bff6c6bff6a69ff6865ff6765ff6665ff6665ff6665ff6665ff6665),
([w10,w3,w93,w2,w1,w0,w5,w6],dL 0x0,dS 0x5c2b1b182712282e172d0f1a1c0d0c031f0224200501,dH 0x6f6eff7a7978ff6f6eff776bff6c6bff6c6bff7669ff7569ff6a69ff6a69ff7467ff7367ff6867ff6c6b67ff6a69ff7265ff7165ff6665ff6665ff6665ff6665ff70ff6f6eff6dff6c6bff6a69ff6867ff6665),
([w136,w3,w4,w2,w1,w0,w6],dL 0x1e00b4,dS 0x5b3b64221732490c2a241b2b0d1803332702282031051a01,dH 0x7c727170ff7b726f6eff7571706eff6c6b01ff746b01ff7a6b01ff77726a69ff79737069ff756e6a69ff746b01ff78777265ff76706765ff756e6765ff746b01ff73696765ff72660201ff71706866ff6f6e6866ff6d6c6b66ff6a696866ff68676665),
([w3,w4,w2,w1,w0,w137,w5,w6],dL 0x0,dS 0xf1b711c680d2f180c27610323022e242028172d360105,dH 0x7b7aff7b7aff7978ff7775ff7675ff7675ff746fff736fff706fff706fff726eff716eff716eff716eff706f6eff6b6aff6d6aff6c6aff6c6aff6b6aff6b6aff6965ff6865ff6765ff6665ff6665ff6665ff6665),
([w4,w2,w1,w39,w0,w138,w5,w6],dL 0x4b00e,dS 0x2d2f0f1b4e1c49180c27610323022e0105242028,dH 0x7602ff756802ff7868ff7675ff777302ff6968ff7675ff747302ff01ff72ff716cff706cff6968ff6d6cff6d6cff6f6bff6e6bff6968ff6e6bff6e6bff6d6c6bff6665ff6a65ff696865ff6765ff6765ff6665ff6665),
([w74,w4,w2,w1,w39,w0,w5,w6],dL 0x3f,dS 0x2f8e0f1b1a1c180c27610323022e242028172d0105,dH 0x7776ff7776ff797874ff7776ff7574ff01ff736eff726eff6f6eff6f6eff716dff706dff706dff706dff6f6e6dff6a69ff6c69ff6b69ff6b69ff6a69ff6a69ff6865ff6765ff666501ff01ff6665ff6665ff6665),
([w94,w3,w4,w2,w1,w0,w52],dL 0x1e9,dS 0x4e4d642322311c2f2a245b0d2b3b0c03591227202832011b05,dH 0x7d777271ff7c776f6eff72716f6eff776c01ff7572716bff7b7a6e6bff78776a69ff79747169ff6f6e6a69ff756b6a69ff78776765ff76716765ff6f6e6765ff756b6765ff74696765ff01ff73727166ff706f6e66ff6d6c6b66ff6a696866ff68676665),
([w3,w4,w2,w8,w1,w0,w52,w6],dL 0x1ec0820cc00d,dS 0x1b1a1c1264222028170105,dH 0x403ff0403ff6d01ff6f0402ff6d02ff0201ff6f0403ff6e6dff02ff01ff6c6b01ff6c6b01ff6a02ff6c6b01ff6c6b01ff0201ff0201ff6a02ff6968ff680201ff6968ff6765ff6665ff6665ff6665ff6665ff6665ff6665),
([w9,w3,w2,w1,w73,w0,w5,w6],dL 0x0,dS 0x52541c2e181e1228172d0f1b1a22242086031f020501,dH 0x706fff706fff7a7978ff736bff776bff6c6bff7669ff7569ff6a69ff736bff706f67ff7467ff6867ff736bff6867ff7265ff7165ff6665ff6c6bff6665ff6665ff706fff6eff6dff6c6bff6a69ff6867ff6665),
([w10,w71,w3,w2,w1,w0,w5,w6],dL 0x0,dS 0x5c2b1b182712172d282e0f1a1c0d0c031f0205012420,dH 0x6f6eff7a7978ff6f6eff776bff6c6bff6c6bff7669ff7569ff6a69ff6a69ff7467ff7367ff6867ff6867ff6867ff7265ff7165ff6665ff6c6b65ff6a69ff6665ff70ff6f6eff6dff6c6bff6a69ff6867ff6665),
([w95,w3,w4,w2,w1,w0,w6],dL 0x1f31f4,dS 0x5b275982221732490c241b2b0d1803331f02282031051a01,dH 0x7c727170ff6f6e01ff746e01ff7b7a726bff71706c6bff796e01ff76726a69ff78737069ff746e01ff6c6b6a69ff77767265ff75706765ff746e01ff6c6b6765ff73696765ff72660201ff71706866ff6f6e6866ff6d6c6b66ff6a696866ff68676665),
([w3,w4,w139,w2,w1,w0,w5,w11],dL 0x7c1f6082,dS 0x3b46020f33152b22031f2e242844202d190105,dH 0x7703ff7001ff737270ff7702ff0201ff0201ff7501ff7372ff767570ff0201ff74ff7372ff7170ff6f0201ff6eff6a69ff6d69ff6c69ff6b69ff6b69ff6a69ff6665ff6865ff6665ff6665ff6665ff6765ff6665),
([w9,w3,w4,w2,w1,w0,w5,w11],dL 0x0,dS 0x52691c1e12282e2d0f1b15226e031f0224200501,dH 0x706fff706fff787776ff6c6bff756bff6c6bff6a69ff7469ff6a69ff6a69ff7367ff7267ff6867ff6c6b67ff6a69ff6665ff7165ff6665ff6665ff6665ff6665ff706fff6eff6dff6c6bff6a69ff6867ff6665),
([w3,w4,w2,w1,w38,w0,w5,w11],dL 0x17f04c,dS 0x1b220f1c6e031215242820021f2d0105,dH 0x740201ff7301ff716dff72ff716dff01ff6f01ff716f6dff706fff706fff6901ff6e68ff6968ff6968ff6968ff6b6aff6d6a01ff6c6a01ff6a01ff6b6aff6968ff6665ff6765ff6665ff6665ff6665ff6665ff6665),
([w3,w4,w2,w1,w0,w140,w11],dL 0x17f07c04c1f30821f7,dS 0x1b3368284f0f3115492203021f01200524,dH 0x750302ff0602ff6f6e03ff6b0401ff0201ff0201ff6a0502ff746e03ff736c6a69ff0201ff70650402ff6f6e03ff6d6c6765ff0201ff726a6965ff717002ff6f6e6603ff6d6c6866ff6b0201ff6a696866ff68676665),
([w95,w3,w4,w2,w1,w0,w11],dL 0x821f41f3,dS 0x5b5968321b49242b221803331f02282031051501,dH 0x787403ff6f6e0302ff0302ff777403ff76706c6bff0302ff757403ff72717069ff0302ff6c6b6a69ff757403ff73706765ff6e0302ff6c6b6765ff72696765ff01ff71706866ff6f6e6866ff6d6c6b66ff6a696866ff68676665),
([w9,w96,w4,w2,w1,w0,w5,w6],dL 0x0,dS 0x520d1c180c12282e172d0f1b1a222303060224200501,dH 0x706fff706fff7a7978ff776bff766bff6c6bff6a69ff7569ff6a69ff6c6b69ff7467ff7367ff6867ff6c6b67ff6a69ff7265ff7165ff6665ff6665ff6665ff6665ff706fff6eff6dff6c6bff6a69ff6867ff6665),
([w141,w3,w4,w2,w1,w0,w5],dL 0x20b11c,dS 0x4e33825428312f1f051c0d253b0c0312022420322d0f01,dH 0x7b7202ff6e0201ff6e6d01ff7a7202ff7471706bff796d01ff767202ff78706a69ff6e6d01ff77746b69ff767202ff75737065ff6e6d01ff74736b65ff736a6965ff72660201ff71706866ff6f6e6d66ff6c6b6866ff6a696866ff68676665),
([w97,w3,w4,w2,w1,w0,w55],dL 0x20e,dS 0x5b3b598222321b2f244e250d4d130c331f02282031051c01,dH 0x7c767271ff7b6e01ff78716f6eff7a766c6bff72716c6bff796e6c6bff77766a69ff78747169ff6f6e6a69ff6c6b6a69ff77766765ff75716765ff6f6e6765ff6c6b6765ff74696765ff01ff73727166ff706f6e66ff6d6c6b66ff6a696866ff68676665),
([w3,w2,w1,w38,w0,w142,w5,w6],dL 0x4c018,dS 0x225b1b1a1c541e6e032712281f02172d20240105,dH 0x7502ff6d67ff746702ff787602ff7574ff6867ff777602ff7574ff01ff73ff7170ff7270ff6d67ff7170ff7170ff6f6bff6e6bff6d67ff6c6bff6c6bff6c6bff6a65ff6965ff686765ff6665ff6665ff6665ff6665),
([w75,w3,w2,w1,w38,w0,w5,w6],dL 0x48,dS 0x227b0f1b1a1c1e6e032712172d2e3a2820021f0105,dH 0x7574ff797876ff7574ff7776ff7574ff01ff7271ff7371ff7271ff7271ff7067ff6f67ff6867ff6867ff6867ff6e65ff6d65ff6665ff6665ff6665ff6665ff6a69ff6c69ff6b01ff01ff6a69ff6867ff6665)]
noncomputable def ptopD7 : List StD := ptopD7p0 ++ ptopD7p1
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ptopC7x0 : levelOK ptopT ptopK ptopP 6 (ptopD6.map Prod.fst) ((ptopD7.drop (0*64)).take 64) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ptopC7x1 : levelOK ptopT ptopK ptopP 6 (ptopD6.map Prod.fst) ((ptopD7.drop (1*64)).take 64) = true := by decide +kernel
theorem ptopI7 : LevelN ptopR ptopT 7 ptopD7 := levelStep ptopB ptopW ptopQ ptopI6 (chunks 64 ptopD7 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact ptopC7x0
  · exact ptopC7x1
  ))
set_option maxHeartbeats 0 in
noncomputable def ptopD8p0 : List StD := [
([w3,w4,w2,w1,w26,w5,w6],dL 0x1501f01801e00e01d016007001,dS 0x1c1b1a2b180c2712220d1f11262021170e0103020504,dH 0x7a79780908ff777102ff727102ff76680704ff75680704ff727102ff74670605ff73670605ff7271060502ff706867060504ff6f6c03ff6e6c03ff6d0302ff6c6803ff6c6703ff6b6501ff6a6501ff69650201ff686501ff676501ff666501),
([w67,w3,w4,w2,w1,w0,w5,w6],dL 0x2502402302201802101d00e01e016020001,dS 0x1827122c28170e1b1c0c031f0224200501,dH 0x6d0c0aff6e0c07ff6d0a07ff750c0806ff6c0a0806ff6b080706ff740c0504ff730a0504ff69070504ff6b6a6905ff710c03ff72670a03ff670703ff716703ff716703ff70650c01ff6f0a01ff650a01ff666501ff666501ff650301ff6e0c0b07ff6d0a0907ff01ff6c6b080706ff6a690504ff68670302ff666501),
([w67,w3,w4,w2,w1,w5,w6],dL 0x2602502402302201802101d00e01e016020001,dS 0x1827122e28172d2b1b1a1c0c0d031f0220240105,dH 0x706f6e0d09ff786b0806ff6d6b0806ff77690504ff76690504ff6a690504ff746703ff756703ff746703ff746703ff736501ff726501ff666501ff666501ff660301ff71706c0c0b07ff6f6e6c0a0907ff6d6c6b080706ff6a690504ff68670302ff666501),
([w3,w4,w2,w1,w0,w5,w143,w6],dL 0x2901801d00e01e028027016001,dS 0x1b0f182723112230172f0d030c021f2d2e0524,dH 0x90403ff090403ff01ff777603ff0904ff0403ff75080703ff73080704ff0403ff716d6c6bff74060503ff69060504ff0403ff716d6a69ff736b6a69ff720302ff676502ff676502ff716d6765ff706c6b65ff706a6965ff6f6601ff686601ff686601ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w0,w5,w6,w144],dL 0x2c02b016001027,dS 0x33232232311a2f0d030c021f19280524,dH 0x2ff050401ff050401ff0504ff0401ff706f01ff0504ff0401ff706f01ff726d6c6bff0504ff0401ff746f01ff726d6a69ff736b6a69ff0301ff710301ff706f01ff726d6765ff6c6b6765ff6a696765ff0201ff710201ff706f6601ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w14,w4,w2,w19,w1,w0,w5,w6],dL 0x3100b03000802f02e002001,dS 0x1c0f2b18171a0d0c2332372203052406192d36350201,dH 0x7a797571ff786f08ff746f08ff776e07ff736e07ff6e0807ff766d02ff756d02ff740802ff730702ff0807ff0807ff6b660807ff720807ff01ff716c05ff706c05ff6f6c0805ff6e0705ff6d060502ff6c6b6603ff6a6501ff696501ff650401ff686501ff670201ff66650301ff0201),
([w29,w14,w4,w2,w1,w0,w5,w6],dL 0x1202f01101000e030032001002,dS 0x1a0f2b1b0d0e181e061222192d030201051f35,dH 0x77767472ff75746d08ff73726d08ff716a06ff706a06ff6d6a0806ff6f6607ff6e6607ff696607ff690706ff0903ff0903ff6d090803ff6a0603ff690703ff6c6802ff6b6802ff680802ff6a0602ff69680702ff01ff0601ff0601ff670601ff02ff67660501ff040301ff650201),
([w18,w14,w4,w2,w1,w0,w5,w6],dL 0x2503401100702101d00e033001002,dS 0xf3c2f131b1211370302192d35010c051f2438,dH 0x77730aff730a06ff767506ff740a09ff6f6909ff6f0906ff730a08ff726708ff6e0806ff670908ff710a03ff706603ff0603ff6f0903ff6e660803ff6d6a02ff6c6a02ff6a070602ff6b6a02ff6b6a02ff01ff0601ff0601ff02ff69680501ff68670401ff660301ff650201),
([w14,w4,w2,w1,w0,w5,w27,w6],dL 0x1d02301101302702a02f002001,dS 0xf3b05233e0d31220302241f32013d2d,dH 0x740502ff680504ff01ff680805ff6d0802ff6f0804ff736805ff72710902ff706e04ff6f6d08ff680705ff690702ff6e0704ff6b0807ff6b6907ff680605ff6a0602ff6e0604ff6d6a0806ff6c6a06ff6b6a690706ff680501ff670201ff650401ff650301ff666501ff666501ff0201),
([w30,w14,w3,w2,w1,w0,w5,w6],dL 0x1103801201a018016002037030,dS 0x1a0f2b110d1c180c27122f30032802242320,dH 0x76757371ff74736c08ff72716c08ff706607ff6f6607ff6a6607ff6e6806ff6d6806ff6c680806ff680706ff0902ff0902ff6c090802ff6a0702ff680602ff6b6902ff6b6902ff690802ff6a690702ff680602ff01ff0601ff0601ff670601ff67660501ff0401ff030201ff650201),
([w14,w3,w2,w1,w20,w0,w5,w6],dL 0x3400200b03803003a039,dS 0x1b1a0d0f37242b181e0c122a1f1705312f02302003283f01,dH 0x7c7b796dff766c07ff7a6c07ff797703ff787703ff760703ff756805ff746805ff6c0705ff730503ff716b05ff726b05ff6b0705ff710503ff700705ff6f6e01ff6e6d01ff6c070401ff060301ff680501ff6b0501ff676601ff6a6601ff660401ff690301ff68660201ff676601ff6501),
([w17,w14,w3,w2,w1,w0,w5,w6],dL 0x2301203100703b01801e036030,dS 0x1a43221c182712170e03022e2820370c1f240542,dH 0x787509ff777605ff750905ff746908ff690908ff6f0805ff736807ff720907ff6e0705ff6e0807ff716602ff700902ff0502ff6f660802ff6e0702ff6c6b02ff6d6b02ff6b060502ff6c6b02ff6c6b02ff01ff0501ff6a6701ff03ff69670401ff68670301ff660201ff650201),
([w14,w3,w2,w1,w0,w5,w6,w28],dL 0x1e02501203002703801c,dS 0x1a2b241f1145332223172f0305022031284401,dH 0x7ff770403ff680603ff6d0604ff760603ff680603ff6f0504ff720503ff680503ff6c0605ff75740704ff737203ff716803ff706d06ff6f6c05ff6b0401ff6e0301ff680301ff6d6b0601ff6c6b0501ff6b6a01ff690401ff660301ff680301ff660201ff676601ff676601ff6501),
([w3,w4,w145,w2,w1,w0,w5,w6],dL 0x2f03f03e03000203d03c,dS 0xf183b0c1c2b271b121a0d1f0346022e2842192d38012034,dH 0x7c787573ff777207ff777207ff7b7a7570ff79787370ff777207ff76756e06ff74736e06ff726e0706ff71706e06ff0705ff0705ff03ff0705ff6f6e070605ff6c6604ff6d6604ff6b6604ff6c6604ff6c6604ff6b660402ff6a6703ff696703ff686703ff686703ff686703ff68670301ff6766650201),
([w146,w3,w4,w2,w1,w0,w5,w6],dL 0x4303f028030042002041,dS 0x2b0f183b0c22271b0d1f033728193835340212202e012d,dH 0x705ff7b7a7473ff0705ff79787471ff0705ff77767371ff75746906ff0705ff73726906ff72716906ff6f6704ff070504ff706704ff6f6704ff6f6704ff6e6502ff660502ff6d6502ff6c6502ff6c6502ff6b0402ff0705ff02ff0705ff0705ff6a69070605ff68670403ff66650201),
([w147,w3,w4,w2,w1,w0,w5,w6],dL 0x4a02f04904804703f02b030046002045,dS 0x1c0c122e0d2d2203021f20280117,dH 0xb05ff0b05ff726e6c0aff0b05ff716b0908ff6e6c6b0aff0b05ff70690706ff6e6c6a0aff6b6a6906ff680504ff6f6704ff6e670a04ff686704ff686704ff0b0502ff6d6502ff666502ff666502ff666502ff650402ff02ff0b05ff6c0b0a05ff6b090805ff6a69070605ff68670403ff66650201),
([w3,w4,w148,w2,w1,w0,w5,w6],dL 0x2100e04d030033001,dS 0xf4a183b0c1c49271b121a2f031f022e28192d38200124,dH 0x7b767371ff757006ff7a7006ff7978736fff7776716fff757006ff74736d05ff72716d05ff706d0605ff6f6e6d05ff0604ff0604ff01ff0604ff6e6d060504ff6b6503ff6c6503ff676503ff6b6503ff6b6503ff67650302ff6a6601ff696601ff686601ff686601ff686601ff686601ff6766650201),
([w3,w4,w2,w1,w0,w5,w149,w6],dL 0x4e04801d00e04704d030013001,dS 0x1b0f4e180c4d27124c4b0d1f2322030230192d38352e0124,dH 0x7b0904ff7c7b09ff01ff7c7b09ff0904ff7a73726fff796e0807ff6e080704ff7877736eff72706f6eff766d0605ff6d060504ff7574736dff72716f6dff71706e6dff650403ff676503ff67650302ff6f676502ff6e6c6502ff6d6c6502ff6b6601ff6a6601ff6a6601ff696601ff686601ff686601ff6766650201),
([w3,w4,w2,w1,w0,w5,w6,w150],dL 0x2b02c030001,dS 0x27501233234f37222d311a2f0d030c021f01281724,dH 0x1ff0403ff0403ff0403ff0403ff706f6e6dff0403ff0403ff706f6c6bff726d6c6bff0403ff79787469ff77766f69ff726d6a69ff756b6a69ff676502ff74676502ff73706f65ff726d6765ff6c6b6765ff6a696765ff686601ff686601ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w36,w3,w16,w2,w1,w0,w5,w6],dL 0xe04c00d04804d052016051,dS 0x1a110d130f0c1c032345372224020128472005,dH 0x77767307ff766c0706ff756c06ff74736f0705ff72716f05ff706c0605ff0803ff0803ff6c0603ff6f670503ff6e6b0702ff6d6b02ff6c6b0602ff6b0502ff6a03ff0401ff0401ff0401ff0401ff0401ff690201ff0401ff0401ff0401ff680401ff670301ff660201ff6501),
([w58,w36,w3,w2,w1,w0,w5,w6],dL 0x4c034047056016,dS 0x1a0d3b0c0f1233232d302f48283f32372202240120,dH 0x79756b05ff6b690504ff786904ff776e0504ff766e04ff6f6904ff756b6805ff74736803ff6f6904ff726e04ff6b660502ff716602ff6f0402ff6e0402ff68660302ff6d6c02ff706c02ff6f0402ff6e6c0402ff6d6c02ff01ff6b670501ff6a6701ff69670401ff03ff68670301ff660201ff650201),
([w36,w3,w25,w2,w1,w0,w5,w6],dL 0x3804804705701603c,dS 0x111a0d180c2b270f123325032337414624192d01382e2f28204205,dH 0x7f7e7876ff7a6906ff7d6906ff7c787305ff7b767305ff7a6906ff79787004ff77767004ff756906ff7473700504ff0602ff726f02ff04ff716f0502ff706f0402ff6e6b01ff6d6b01ff6c6b01ff6c6b01ff6c6b01ff6b0201ff686701ff6a6701ff69670301ff686701ff686701ff660201ff6501),
([w59,w36,w3,w2,w1,w0,w5,w6],dL 0x4d04a048047045016,dS 0xd1a180c1b0f12331f222328440302240120,dH 0x727105ff727105ff76756f6dff74710504ff736f6904ff6d6c6904ff72710503ff706f6803ff6e6d6803ff6c696804ff0602ff0602ff0602ff0602ff0602ff0602ff0602ff0602ff6b6a02ff6b6a02ff01ff03ff0501ff670501ff69670401ff68670301ff660201ff650201),
([w9,w36,w3,w4,w2,w1,w0,w5,w6],dL 0x4b023058,dS 0x52181f323a0302314f4a48471a222401,dH 0x302ff716b02ff746d03ff736aff0302ff6f02ff6e69ff0302ff6e6b02ff7269ff7102ff6603ff706b66ff6f02ff6e6602ff0301ff6d01ff0301ff0301ff0301ff0302ff6c01ff030201ff6b0201ff6a01ff6901ff03ff02ff0302ff68ff67ff0302ff0302ff6603ff650201ff030201),
([w3,w151,w4,w2,w1,w0,w5,w6],dL 0x2f03f059016002036,dS 0xf55183b0c1c22271b121a54031f022042172d0501,dH 0x7974716fff786e06ff736e06ff7776716dff75746f6dff736e06ff72716b05ff706f6b05ff6e6b0605ff6d6c6b05ff0403ff0403ff0403ff0403ff0403ff0604ff0604ff02ff0604ff6c6b060504ff6a690301ff686502ff676502ff666502ff666502ff666502ff666502ff66650201),
([w3,w4,w2,w1,w0,w5,w152,w6],dL 0x28043016002,dS 0x2b183b270f1b125723222817562f0d030c021f2d200537,dH 0x403ff0403ff01ff7b77766dff0403ff0403ff7a79766bff0403ff0403ff726d6c6bff78777669ff0403ff75746f69ff726d6a69ff736b6a69ff716502ff676502ff676502ff726d6765ff716c6b65ff716a6965ff706601ff686601ff6f686601ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w0,w5,w6,w153],dL 0x5b01804903f01e05900201c,dS 0x2b5b0d185a0c1a2759581233221f232e4228312f0302192005,dH 0x2ff770803ff776b08ff0803ff7d7c746aff7b776b6aff69070603ff7a797469ff78776b69ff716f6a69ff68050403ff76757468ff73726b68ff71706a68ff706f6968ff6c6603ff6c6603ff6e6603ff6d6603ff6c6603ff6c6603ff67650302ff0302ff6b65030201ff6a676501ff69676501ff68676501ff67666501),
([w51,w37,w4,w2,w1,w0,w5,w6],dL 0x4b03104905d002001,dS 0xf2b183b1a2a331f20192d2201364617312f03052835,dH 0x7a77766aff796905ff6a690605ff78776804ff766a6806ff6f6905ff756c05ff746c0605ff6f6905ff736c05ff726603ff6a660603ff6f0503ff68660403ff6c0503ff716d02ff706d02ff6f0502ff6e6d02ff6c0502ff01ff6b6701ff6a670601ff69670501ff68670401ff02ff660301ff650201),
([w37,w15,w4,w2,w1,w0,w5,w6],dL 0x1804b01403f059001002,dS 0x1a0f2b23221b12020c1f2006174d2f05280135,dH 0x7776726aff756905ff6a690605ff0705ff746f05ff736905ff726e6c04ff716c6a0604ff70690504ff6f6e0504ff6d6703ff6a670603ff670503ff670503ff6c670403ff6b6802ff6a680602ff69680502ff01ff680402ff670302ff0301ff0301ff0301ff0301ff660301ff02ff650201),
([w37,w24,w4,w2,w1,w0,w5,w6],dL 0x2f04903f03d062001002,dS 0xf2b183b0c1a1b120e0d1f2e2848054742192d22350138,dH 0x7b767573ff7a6807ff726807ff7978756eff7776736eff726807ff75716c05ff74736c05ff726807ff716e6c05ff6f6b04ff706b04ff680704ff6f6b04ff6f6b04ff0702ff0702ff01ff6e6d0602ff6d6c0502ff6b0402ff6a6601ff696601ff68660301ff676601ff676601ff02ff650201),
([w54,w37,w4,w2,w1,w0,w5,w6],dL 0x5904304903f042002001,dS 0x2b0f1c183b0c271b1a120d1f3d2d0305022001,dH 0x756f06ff7776706dff756f06ff74737069ff726f0605ff726d6905ff71706704ff6f6e0604ff6d6c6704ff6c696704ff0703ff0703ff0703ff0703ff0703ff0702ff0702ff0702ff6b6a02ff6b6a02ff01ff0601ff02ff680601ff69680501ff68670401ff660301ff650201),
([w10,w37,w3,w4,w2,w1,w0,w5,w6],dL 0x4c025063,dS 0x5c1b1c031202281a0c1f565553460f0d2005,dH 0x302ff767503ff746b02ff0302ff736aff736b02ff0302ff7269ff7102ff6d69ff7002ff6f6603ff6602ff6e6603ff6d03ff6503ff0201ff6b01ff0201ff0201ff0201ff030201ff6c01ff6b0201ff6a01ff6901ff02ff03ff68ff0302ff67ff0302ff0302ff6602ff650301ff030201),
([w154,w3,w4,w2,w1,w0,w5,w6],dL 0x2103f00406405903e001,dS 0x5f183b0f0c1a1c5e492e28031f0224200501,dH 0x74737170ff6f6e07ff766e07ff7574736bff7271706bff6f6e07ff0605ff0605ff0605ff0605ff6c670302ff6d670302ff67070302ff6c6b6702ff0605ff0601ff0601ff0601ff0601ff650501ff0601ff0706ff0706ff01ff6b0706ff6a690504ff68670302ff666501),
([w3,w4,w2,w1,w0,w5,w155,w6],dL 0x6a06902106601d05903e065028001,dS 0x2b182a0f1b234c2228172f0d030c121f2d200524,dH 0x750a0902ff0302ff01ff7875746dff6e0802ff0302ff77746b07ff6c070602ff0302ff716d6c6bff76757469ff0302ff0302ff716d6a69ff736b6a69ff70650504ff65050402ff72650302ff716d6765ff706c6b65ff706a6965ff6f6601ff686601ff686601ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w0,w5,w6,w156],dL 0x2c01d05903e06b02b001,dS 0x6133234f2e22283d311a2f0d030c271f19200524,dH 0x1ff0702ff0302ff0702ff0302ff706f6e6dff6b070602ff0302ff706f6c6bff736d6c6bff0302ff0302ff78776f69ff736d6a69ff766b6a69ff65050402ff75650302ff74706f65ff736d6765ff726c6b65ff726a6965ff686601ff686601ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w29,w46,w4,w2,w1,w0,w5,w6],dL 0x3f06d04d06c001002,dS 0x2b0f0d1a181e28322e312422035d2001173d1f053536,dH 0x79777371ff7a79736fff7877716fff766d05ff756d05ff6e6d05ff0603ff0603ff0603ff0603ff74736c04ff72716c04ff706f6c04ff6e6d05ff0603ff0602ff0602ff0602ff6d0502ff01ff6c6b0402ff6a6601ff696601ff676601ff02ff680301ff676601ff650201),
([w34,w46,w3,w4,w1,w0,w5,w6],dL 0x3f00406e003,dS 0x2b5f183b320f2e311a2422252803200c022a611f460547,dH 0x77767473ff7b777670ff7a747370ff7978766cff74736e6cff71706e6cff77766f6dff7574736dff7271706dff6f6e6d6cff0402ff0402ff0402ff0402ff0402ff0402ff0402ff0402ff0402ff6b0402ff01ff6a6701ff696701ff0301ff686701ff686701ff660201ff650201),
([w9,w46,w3,w4,w2,w1,w0,w5,w6],dL 0x3f058,dS 0x52180c0d282e05064f4c5f5d02010f1b1a2223031f612420,dH 0x6e6dff6e6dff7c7372ff7b69ff7a69ff6a69ff6e6d67ff6867ff7972ff6867ff7865ff7765ff6665ff6a6965ff6867ff7401ff7301ff7201ff6901ff767501ff6501ff7401ff7301ff7201ff7101ff70ff6501ff6fff6e6dff6cff6bff6a69ff686702ff6665ff0201ff0201),
([w50,w4,w2,w19,w1,w0,w5,w6],dL 0xc01d01007000206f04d001,dS 0xf2b18171a0d0c1223322e31222803380506192d363502200124,dH 0x7e7a7573ff7d7208ff797208ff7c757006ff7a787370ff797208ff7b6e04ff7a6e04ff790804ff78070604ff6d6805ff776805ff6d6805ff7670680605ff01ff75716502ff74736502ff72676502ff71706502ff6f6e04ff6d68650302ff6c6601ff6b6601ff02ff6a6601ff690401ff68660301ff6766650201),
([w3,w76,w2,w1,w0,w5,w6],dL 0x7204b07101802f04900302e016002051,dS 0x2b111a1c180c0d0327121f022e242820172d0105,dH 0x76750a09ff7877720b07ff7675720a0907ff74710806ff73710806ff737271080706ff706d05ff6f6d05ff6e6d05ff6e6d0504ff6a6903ff6c6903ff6b6903ff6a6903ff6a6903ff686502ff676502ff666502ff666502ff666502ff66650201),
([w157,w3,w2,w1,w0,w5,w6],dL 0x4c07404b07304802f049003052030002037,dS 0x2b111a1c180c0d0327126202192d38352e2428200501,dH 0x78770a09ff7a79740c0b07ff7877740a0907ff76730806ff75730806ff757473080706ff726f05ff716f05ff706f05ff706f0504ff6e6502ff6d6502ff6c6502ff6b6502ff6b6502ff686703ff6a6703ff696703ff686703ff686703ff6665030201),
([w3,w4,w2,w19,w1,w20,w0,w5,w6],dL 0x7601007500b,dS 0x1c2b0c1b1a0d531247360502010628,dH 0x736fff726eff726eff7003ff7303ff7203ff0301ff0301ff0301ff71ff7001ff6f01ff6e01ff0301ff6d02ff6b68ff6c6801ff6b68ff6b03ff6803ff03ff0403ff0403ff0403ff01ff6501ff040301ff6501ff0201ff0201ff0201ff670201ff6a67ff69ff686766ff6501),
([w17,w3,w4,w2,w19,w1,w0,w5,w6],dL 0x3107601a020,dS 0x1c18031b1a540c1f47022401,dH 0x706cff6d6b04ff7004ff6f6aff6e6aff6e04ff6d01ff6c01ff6b01ff6a01ff0402ff0402ff6867ff0402ff69ff0302ff0302ff0302ff0302ff0403ff6803ff0201ff0201ff0201ff0201ff04ff6504ff0403ff0403ff0403ff02ff0403ff040301ff686702ff66ff650201),
([w3,w4,w2,w19,w1,w0,w5,w6,w28],dL 0x407601607801a,dS 0x1c2b18581a0c2712031f2044192d0d2f360502062801,dH 0x1ff7604ff7a7776ff6b04ff796bff6c6bff7504ff7872ff7572ff7572ff0401ff7701ff7601ff6c01ff7501ff0501ff746801ff736801ff6b6801ff726801ff71ff70ff0401ff0401ff0401ff0401ff040302ff6f6866ff650201ff6e65ff6d65ff6c6b65ff6a65ff69ff686765ff6665),
([w35,w3,w4,w19,w1,w0,w5,w6],dL 0x7c01401001e00307b00407a,dS 0x1c2b641a1f0d0c2e6224122a20472802010b,dH 0x767308ff757107ff710807ff0706ff0706ff0806ff747203ff73720803ff710703ff700603ff6a6806ff6f6806ff6d6806ff6a6806ff6e0603ff0603ff0603ff650603ff666503ff02ff6d650503ff696702ff6c6702ff696702ff0402ff6b0302ff6a696867ff67666501),
([w3,w4,w2,w77,w1,w0,w5,w6],dL 0x2b07f04b07e01400300d02f00207d031,dS 0x1c181b1a1203232e542847192d0d350206012024,dH 0x78767508ff766b04ff78090804ff777207ff75090807ff730704ff760b0a04ff75090804ff03ff730704ff6e6906ff746906ff690604ff737269070601ff69040201ff6f650501ff71650501ff706b04ff6f650501ff66050401ff6f6e6965ff6d6703ff6c6703ff6b670301ff6a6703ff67030201ff6968670201ff67666501),
([w63,w3,w4,w2,w1,w0,w5,w6],dL 0x7c003043028002080,dS 0x2b1823320f22030c022847190d3d242e012d,dH 0x403ff7673726aff0403ff756f06ff0403ff706f06ff6e6c05ff0403ff6e6c05ff746f6c0605ff73726d67ff0403ff716a6867ff706f6d67ff6e6d6c67ff6b6502ff660302ff6a6502ff696502ff696502ff686502ff0403ff02ff0403ff0403ff0403ff670403ff66650201),
([w158,w3,w4,w2,w1,w0,w5,w6],dL 0x8505b02f08200304c02b002081,dS 0x1c0c0d1a22030220280117,dH 0x6c0803ff0803ff6f6c08ff080603ff6e0806ff6b6a0706ff080503ff6c0805ff6d690705ff690605ff080403ff6c0804ff6d670704ff680604ff670504ff090302ff6c0902ff666502ff660602ff650502ff650402ff02ff090803ff6b080703ff6a0603ff690503ff68670403ff66650201),
([w3,w4,w2,w19,w1,w0,w5,w6,w21],dL 0x87085086006012010,dS 0xf2b03132218663b311a124728192d0d2f36050201062024,dH 0x7cff060501ff7473ff7801ff7b6cff6d6cff7aff797701ff7401ff787701ff0401ff7675ff7473ff6d6cff0301ff6901ff7169ff7269ff7169ff6901ff01ff7065ff0201ff0201ff0201ff7065ff650201ff7065ff6b68ff6f68ff6e68ff6d6c68ff6b68ff6aff696867ff6665),
([w10,w3,w4,w2,w19,w1,w0,w5,w6],dL 0x4c02502b001063,dS 0x5c1b180c2712232e28142b050f1c0d036502242001,dH 0x6c04ff79786fff6c04ff7704ff766aff6a04ff0403ff6c01ff0401ff7601ff7504ff7468ff6804ff736a68ff04ff7104ff7266ff6604ff7166ff0501ff7166ff706501ff0401ff6f6501ff0401ff6eff0401ff0401ff6dff6c04ff6bff6a04ff040301ff6968ff6766ff650201),
([w3,w4,w2,w159,w1,w0,w5,w6],dL 0x2508a08908801002101d003059031001,dS 0x181b1c0c0327122e281f192d2f3502200124,dH 0x75740b08ff750b06ff746a0906ff760b0705ff74737207ff72070605ff750b0a06ff74090806ff01ff7372070605ff716804ff706804ff6d6804ff6d6804ff6d680402ff6e650302ff6f650302ff6a676503ff6e650302ff67650302ff6e6d6865ff6c6601ff6b6601ff6a660201ff696601ff660201ff68660201ff6766650201),
([w3,w4,w2,w1,w0,w5,w160,w6],dL 0x8b01d00305903e04b001,dS 0x2b0f183b4d2a234b220d030c12281f2d310124,dH 0x702ff0702ff01ff7776746eff0702ff0702ff75746c06ff71070602ff736702ff6f6e6d6cff726905ff690502ff670502ff6f6e6b69ff716c6b69ff6a650403ff65040302ff706702ff6f6e6a65ff6d6c6a65ff6b6a6965ff0201ff68660201ff670201ff0201ff0201ff0201ff66650201),
([w3,w4,w2,w1,w0,w5,w6,w161],dL 0x2c01d00305902b03e001,dS 0x6661332332502e22282d311a2f0d030c271f01201724,dH 0x1ff0703ff0703ff0703ff0703ff706f6e6dff6b070603ff7a7503ff706f6c6bff736d6c6bff690503ff750503ff79786f69ff736d6a69ff776b6a69ff65040302ff76757265ff74706f65ff736d6765ff726c6b65ff726a6965ff686601ff686601ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w51,w4,w2,w1,w0,w31,w5,w6],dL 0x408f03e05904b08e049002001,dS 0x192d183b362a0f3349231a010c461f1731352f0338280520,dH 0x7976726cff7c7102ff7b7102ff746a04ff6c6a0504ff01ff7a797669ff726c6905ff787102ff746a04ff77766e08ff756e6c05ff71090802ff746a04ff736f6e69ff67650706ff726c650705ff71070602ff6a650604ff70696765ff6f6e6765ff6d6601ff6c660501ff6b0201ff6a660401ff69660301ff0201ff68676665),
([w51,w3,w4,w7,w1,w0,w5,w6],dL 0x9000300208e06600401e07d,dS 0x1a0f68180c2a61322e3154201f46192d0127122f0347280205,dH 0x7d7c7674ff7b766a05ff74736a05ff7a766904ff79746904ff796a690805ff787003ff777003ff0703ff717003ff76726702ff75746702ff736a6705ff72696702ff717003ff6f6d01ff6e6d01ff6d6a0501ff6d690401ff060301ff6d670201ff6c6601ff6b6601ff6a660501ff69660401ff680301ff67660201ff6501),
([w3,w162,w4,w2,w1,w0,w5,w6],dL 0x400e02f04d00206e,dS 0xf2b69183b0c1a25322e31220328024220172d0501,dH 0x7973716fff786e04ff776e04ff7675716dff74736f6dff726e04ff0605ff0605ff0605ff6b0605ff716c6903ff706f6903ff6e690403ff6d6c6903ff6c6b0503ff0504ff0504ff02ff0504ff6b050401ff6a69050403ff686502ff676502ff666502ff666502ff666502ff666502ff66650201),
([w3,w4,w2,w1,w0,w5,w163,w6],dL 0x400e04302804d002,dS 0x2b0f183b23322e5722284717332f0d030c02612d200524,dH 0x403ff0403ff01ff7b7a766dff0403ff0403ff7978766bff0403ff0403ff736d6c6bff0605ff0403ff0403ff0605ff776b690605ff76726502ff67040302ff75746f65ff736d6765ff726c6b65ff72716965ff706601ff686601ff6f686601ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w0,w5,w6,w164],dL 0x9206604900404702b04d002,dS 0x6a12336423592e22280f3d311a2f0d030c022a19200524,dH 0x1ff0803ff0803ff0803ff767203ff706f6e6dff6b070603ff7b7203ff706f6c6bff746d6c6bff6a050403ff726a0403ff7a796f69ff746d6a69ff78776b69ff67040302ff76737265ff75706f65ff746d6765ff736c6b65ff736a6965ff686601ff72686601ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w65,w15,w4,w2,w1,w0,w5,w6],dL 0x6600300e09403e001002,dS 0x2b0f0d1a1247322e3122530228173d053523240136,dH 0x78767371ff79787370ff77767170ff0704ff0704ff680704ff746e05ff756e05ff746e05ff6f0504ff736d6703ff72716703ff706d6703ff6f6804ff6e6d0503ff6c6902ff6b6902ff6a6902ff01ff69060502ff6a6902ff0501ff0501ff0501ff680401ff02ff67660301ff650201),
([w65,w3,w4,w1,w13,w0,w5,w6],dL 0x4909500100e00309405e,dS 0x2b120328320f2e311a2422200d02472a231f6b01,dH 0x74737170ff7874736cff71706e6cff6b6a03ff776a03ff6b6a03ff0706ff0706ff0706ff7606ff7574736dff7271706dff6f6e6d6cff6b6a03ff68070602ff0401ff0401ff0401ff050301ff0401ff0401ff0401ff0401ff660401ff690301ff68660201ff676601ff6501),
([w10,w65,w3,w4,w2,w1,w0,w5,w6],dL 0x2b025063,dS 0x5c1b180c272e28332b2324010f1c0d0302200517,dH 0x6b02ff787770ff6b02ff7602ff7569ff6902ff7402ff716b68ff6802ff6f6968ff7202ff7367ff6702ff7267ff7267ff6665ff0201ff7001ff0201ff0201ff0201ff030201ff7101ff700201ff6f01ff02ff6e01ff6dff6cff6b02ff6aff6902ff6802ff6702ff666501ff030201),
([w3,w4,w40,w1,w0,w5,w6],dL 0x250a30890210a205903e006003001,dS 0xf2b0d1c3b232712282e240c531f192d2f0b022001,dH 0x797675090806ff7875690a0907ff777669080706ff756d03ff746d03ff6d6903ff736702ff726702ff6c6702ff6c0302ff71660504ff70660504ff6f660504ff6e6d03ff6c6702ff6b6501ff6a6501ff696501ff686501ff67650201ff666501),
([w68,w3,w4,w1,w0,w5,w6],dL 0xa60250a50210a405903e006004001,dS 0x2b1b1a0d1c18282e24200c03172d27121f020501,dH 0x7776740a06ff787775090807ff7675740706ff736d03ff6e6d03ff6e6d03ff726f0504ff716f0504ff706f0504ff6e6d03ff6c6501ff6b6501ff666501ff666501ff666501ff6a6702ff696702ff686702ff686702ff686702ff666501),
([w165,w3,w4,w2,w1,w0,w5,w6],dL 0x140250aa0280210a90060a800e00405903e0a7001,dS 0x4a130c27122e282f1b1a1c031f02242001,dH 0x6d6b0d09ff6d0d0aff756e0aff740d08ff736a08ff6a0a08ff726d0d06ff716b6806ff6e680a06ff6a690806ff6f0d0403ff706b6604ff6e660a04ff6f6a0803ff6f696806ff0e01ff0e01ff6e0a01ff6a0801ff0e01ff650e01ff6d0d0c0aff6c6b0b0a09ff01ff6a080702ff69680605ff67660403ff650201)]
set_option maxHeartbeats 0 in
noncomputable def ptopD8p1 : List StD := [
([w3,w4,w2,w1,w0,w5,w166,w6],dL 0xad0ac08905903e0ab04b001,dS 0x3b0f2723220d1e0c02281f2d4d0124,dH 0x802ff0302ff01ff737207ff0802ff0302ff73726c07ff0302ff0302ff6f6e6d6cff716906ff690602ff0302ff6f6e6b69ff706c6b69ff6a650504ff65050402ff670302ff6f6e6a65ff6d6c6a65ff6b6a6965ff0201ff68660201ff670201ff0201ff0201ff0201ff66650201),
([w3,w4,w2,w1,w0,w5,w6,w167],dL 0x2c05903e0ae02b001,dS 0x123323662e22282d311a2f0d180c021f01201724,dH 0x1ff0602ff0302ff0602ff0302ff706f6e6dff0302ff0302ff706f6c6bff736d6c6bff0602ff0302ff78776f69ff736d6a69ff766b6a69ff65050402ff75650302ff74706f65ff736d6765ff726c6b65ff726a6965ff686601ff686601ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w15,w4,w2,w1,w0,w31,w5,w6],dL 0x250050b10b003e05904b0a703f001,dS 0xf2d3b23491b121f2c01530c06174d352f0238280520,dH 0x7a750aff750a03ff797103ff750a03ff6c6a0403ff01ff780a08ff776f08ff71090803ff766a03ff756e6902ff746c690402ff710703ff6a690302ff736f6902ff67650605ff726c650504ff71060503ff6a650503ff706f6765ff6e696702ff6d6601ff6c660401ff6b0301ff6a660301ff02ff69660201ff68676665),
([w15,w3,w4,w7,w2,w1,w0,w5,w6],dL 0x7c0140030b007d,dS 0x330f22232e24016c664d2f03282005,dH 0x6b05ff6b6904ff6a0504ff6b04ff6a04ff6905ff0502ff7302ff0504ff7002ff7202ff0502ff71ff7002ff04ff6766ff6f66ff6604ff6704ff6602ff6e02ff0401ff0401ff6901ff6d6c01ff0401ff0401ff6601ff6b01ff6a01ff6901ff68ff030201ff0201ff6766ff65),
([w44,w15,w3,w4,w2,w1,w0,w5,w6],dL 0xac0b00b3081,dS 0x152b0d1b27332e6c664d2f0328050f2223022001,dH 0x78706fff7704ff7604ff757004ff736f04ff6e69ff7404ff7303ff6903ff6803ff6c04ff7204ff6e6966ff6c66ff6603ff7001ff6f01ff6e01ff716501ff650301ff6601ff7001ff6f01ff6e01ff6dff030201ff6c01ff6bff6aff0403ff6903ff6803ff67ff6603ff650301ff030201),
([w32,w15,w3,w4,w2,w0,w5,w6],dL 0x6609e0180340060020b5005,dS 0x1a68270f123325322e315420192d0201181e2f2803230c5348,dH 0x7d7a7674ff7c6b05ff736b05ff7b7a766fff7978746fff776b05ff76726a06ff75746a06ff736b05ff726f6a06ff716e02ff706e02ff6b0502ff6f6e0802ff6e6a0602ff6d6902ff6c6902ff6b0502ff690702ff6a690602ff01ff0501ff686601ff0401ff686601ff676601ff030201ff650201),
([w15,w3,w4,w2,w0,w5,w6,w21],dL 0x250660180050ac0a009f,dS 0xf2b236a33530c285a31221f192f022001034d6e1805,dH 0x7a0403ff740403ff680703ff700704ff790703ff680703ff787404ff777203ff766803ff706d07ff757404ff73720503ff716803ff706d07ff6f6c6b0605ff6a0401ff6e0301ff680301ff6d0701ff6c6a0601ff6b6a0501ff690401ff660301ff680301ff676601ff660201ff676601ff6501),
([w9,w15,w3,w4,w2,w1,w0,w5,w6],dL 0x8901404b0b6058,dS 0x1c6902664a28050f22231f24,dH 0x6903ff6d6c04ff7004ff6d04ff670403ff6f6cff6d6966ff6603ff6e6c04ff6604ff6b65ff6503ff6b04ff6b04ff6b6665ff0301ff0401ff0301ff0301ff0301ff0301ff6d01ff030201ff6c0201ff03ff0501ff6b01ff6aff6903ff04ff68ff6703ff6603ff6503ff0401ff030201),
([w3,w4,w2,w1,w168,w0,w5,w6],dL 0x6601d02f04d0020b7,dS 0x1a2b69181e270f12335d322e31224828172d03021f01200524,dH 0x7d777371ff7c7004ff7b7004ff0504ff0504ff02ff7a6b05ff796b05ff6b0504ff6b0504ff78777369ff76757169ff706a0604ff0504ff746b05ff736e6503ff72716503ff70670403ff65050403ff6f6e6b65ff6e6a6965ff6d6602ff6c6602ff686602ff68660201ff6b686601ff6a696866ff68676665),
([w169,w3,w4,w2,w1,w0,w5,w6],dL 0x430280020b9,dS 0x2b183b275d320f220d030c02281f1724052d,dH 0x403ff7671706eff0403ff7574706cff0403ff6f6e6d6cff73717069ff0403ff6f6e6b69ff726c6b69ff71706a67ff0403ff6f6e6a67ff6d6c6a67ff6b6a6967ff686502ff660302ff666502ff666502ff666502ff666502ff0403ff02ff0403ff0403ff0403ff670403ff66650201),
([w170,w3,w4,w2,w1,w0,w5,w6],dL 0xbd02f0bc06603f04d04802b0020bb,dS 0x1c1e22122e1f3d190d030220240517,dH 0xa03ff0a03ff73716b09ff6a0a03ff726a0aff716a0a09ff0a03ff70690706ff6e6b6906ff6a690a06ff0a03ff6f670504ff6b686704ff6a670a05ff6e69070605ff0a0302ff6d6502ff6c6502ff6c0a02ff6c6502ff67650402ff02ff0a03ff6b0a0903ff6a080403ff69070603ff6867050403ff66650201),
([w3,w4,w2,w1,w79,w0,w5,w6],dL 0xbe06602100e04905903e001,dS 0xf1b1c49182712232e28172d030c021f01200524,dH 0x78777608ff77750806ff767506ff0604ff0604ff01ff746b04ff6c6b04ff6c0604ff6c0604ff73690705ff72690705ff6a070605ff69060504ff716b6a69ff6f650302ff70650302ff67650302ff67650302ff6f6c6b65ff6f6a6965ff6e6601ff6d6601ff686601ff686601ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w0,w5,w171,w6],dL 0x820c10c00140490050bf00e06605902803e001,dS 0xf2b4e274c232e314b2228172f0d1e0c021f2d200524,dH 0x7a0d0c03ff0b03ff01ff796d0aff6e0a03ff787203ff6b09080705ff75070503ff75720503ff716d6c6bff77690605ff69060503ff767203ff716d6a69ff756b6a69ff70650402ff65040302ff74737265ff716d6765ff706c6b65ff706a6965ff6f6601ff686601ff686601ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w0,w5,w6,w172],dL 0x2c05902b03e001,dS 0x123323324f2e22283d311a2f0d180c021f19200524,dH 0x1ff0503ff0503ff0503ff0503ff706f6e6dff0503ff0503ff706f6c6bff736d6c6bff0503ff767503ff79786f69ff736d6a69ff776b6a69ff65040302ff76757265ff74706f65ff736d6765ff726c6b65ff726a6965ff686601ff686601ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w53,w3,w4,w2,w8,w0,w5,w6],dL 0x820660490b7,dS 0x6927123323320f2e311a24222b0c532002281f3505480301,dH 0x77767304ff77767104ff7c747370ff6e0402ff786e02ff03ff7b77766aff7a79736aff706c6a03ff786e02ff77766d6bff7574736bff7271706bff6f6e02ff6d6c6b6aff0201ff0201ff0201ff69680201ff0201ff0201ff0201ff0201ff0201ff6702ff0201ff660201ff6501),
([w60,w53,w3,w4,w2,w0,w5,w6],dL 0x490bd0bb006,dS 0x12330f322e311a24220d2002281f6e183b230c530503,dH 0x787703ff787703ff75747271ff787703ff7a79746dff72716f6dff787703ff7675746eff7372716eff706f6e6dff0402ff0402ff0402ff0402ff0402ff0402ff0402ff0402ff0402ff6c6b02ff01ff6a03ff0301ff670301ff696701ff686701ff660201ff650201),
([w9,w53,w3,w4,w2,w1,w0,w5,w6],dL 0x7014058,dS 0x1c3b0d69122e28356f0503010f1b220c231f022420,dH 0x6d6cff6c02ff7902ff7802ff6a6902ff777669ff6d6c67ff7567ff6702ff6802ff7365ff7465ff6502ff7302ff6867ff0201ff0201ff727001ff717001ff0201ff0201ff0201ff0201ff0301ff6fff0201ff0201ff6eff6d6cff02ff6bff6a6902ff6867ff6665ff0201ff0201),
([w3,w173,w2,w1,w0,w5,w6],dL 0x4c0c504b02f0c403f047006002030039,dS 0x2b1b1a0d1c181e27121f02035d2e2428192d3801352005,dH 0x79770907ff7b7a780b0a08ff797877090807ff766f04ff756f04ff706f04ff74710605ff73710605ff72710605ff706f04ff6c6602ff6e6602ff6d6602ff6c6602ff6c6602ff6b6703ff6a6703ff696703ff686703ff68670301ff66650201),
([w80,w3,w2,w1,w0,w5,w6],dL 0xc704b02f0c603f01e006016002056,dS 0x2b1b1a0d1c180c27121f020323172d2e2428200105,dH 0x77750907ff7978760a08ff777675090807ff746d04ff736d04ff6e6d04ff726f0605ff716f0605ff706f0605ff6e6d04ff6c6502ff6b6502ff666502ff666502ff666502ff686703ff6a6703ff696703ff686703ff686703ff66650201),
([w3,w174,w4,w2,w1,w0,w5,w6],dL 0x2f03f01000f0020b5,dS 0x1c0f7025181e1b121a020d2e28032a20352401,dH 0x7776716fff756d06ff746d06ff736a04ff726a04ff6a0604ff716e6905ff706f6905ff6e6d0605ff6a690504ff6b6604ff6c6604ff680604ff6b6604ff6b6604ff0604ff0604ff02ff6a060401ff69060504ff686604ff0402ff0402ff0402ff67650402ff0402ff660402ff65030201),
([w3,w4,w2,w1,w0,w5,w175,w6],dL 0x43002010,dS 0x2b180c270f1b12711a1f22020d5d032e283d012024,dH 0x301ff727103ff02ff7975746dff0301ff727103ff786b01ff770301ff770301ff6c6b01ff7675746eff0301ff7372716eff706f6e6dff6c6b01ff696501ff6a6501ff6a6501ff666501ff696501ff696501ff0201ff686701ff0201ff0201ff686701ff686701ff666501),
([w3,w4,w2,w1,w0,w5,w6,w176],dL 0xc905b04c02b04d00209f,dS 0x6a12335d5a3b2e1a2248282d312f03021f01201724,dH 0x2ff070604ff720604ff0604ff0604ff726d06ff0604ff0604ff726d06ff71706c6bff0604ff797404ff78776d69ff716c6a69ff766b6a69ff65050403ff75746f65ff73726d65ff716c6765ff706f6b65ff6f6a6965ff686602ff68660201ff6e6d6601ff6c686601ff6b686601ff6a696866ff68676665),
([w50,w29,w4,w2,w1,w0,w5,w6],dL 0x1000f00b04d002001,dS 0x1c1b1a0f2b2206122e280d1f0538192d0302200135,dH 0x79787776ff756f05ff746f05ff0604ff0604ff0604ff736804ff726804ff680504ff680604ff706706ff716706ff670605ff70690604ff680604ff0602ff0602ff6f6c0502ff01ff6e0402ff6d6c02ff6b6601ff6a6601ff02ff690401ff68660401ff67660301ff650201),
([w29,w3,w4,w7,w2,w1,w0,w5,w6],dL 0x7c04b0030cd0100cc047,dS 0x330f225d031f312824013b1a0d0c2005,dH 0x6a07ff736a68ff6807ff0702ff6e02ff0702ff0702ff7402ff0702ff7170ff7302ff070602ff72ff717003ff6fff6d6602ff6e02ff6c6602ff6d66ff6d66ff6c6603ff6a04ff6904ff6804ff6b02ff6b02ff040302ff6b0402ff6a04ff6904ff6804ff67ff0501ff040301ff660201ff65),
([w44,w29,w3,w4,w2,w1,w0,w5,w6],dL 0xcc0470c90870100ce,dS 0x1c2b18013b0c64050f1a220d5d03022820,dH 0x75716cff7403ff0403ff730603ff0403ff6968ff6f03ff0403ff6b06ff6968ff6603ff0403ff6b06ff6665ff6665ff710401ff6c0401ff6a01ff7206ff7206ff720601ff7101ff6c01ff6a01ff70ff6f01ff060501ff6eff6dff6c0403ff6b6aff696802ff67ff666502ff0201ff0201),
([w10,w29,w3,w4,w2,w1,w0,w5,w6],dL 0x4c034082025063,dS 0x1b18123120021a701f0d03,dH 0x302ff6f04ff6c6802ff6e02ff0403ff6502ff0302ff6d67ff6a02ff0403ff0302ff6c69ff6b6802ff0403ff6a67ff0401ff0201ff6801ff0201ff0201ff0201ff030201ff6901ff680201ff02ff6701ff0501ff03ff04ff0302ff66ff650402ff0302ff0302ff040301ff030201),
([w3,w4,w2,w1,w0,w5,w177,w6],dL 0xd10d001001d0890cf02805903e02f001,dS 0xf2b1827232e724e22030c02281f2d4a0124,dH 0x760b0a02ff0605ff01ff756702ff0605ff060502ff746c0908ff6d090802ff0605ff6e6702ff736907ff690702ff6f690605ff6e6702ff726c6b69ff6a650403ff65040302ff71706f65ff6e6702ff6d6c6a65ff6b6a6965ff0201ff68660201ff0201ff670201ff0201ff0201ff66650201),
([w3,w4,w2,w1,w0,w5,w6,w178],dL 0x2c05902b03e001,dS 0x123323734f2e22282d311a490d030c021f01201724,dH 0x1ff0503ff0503ff0503ff0503ff706f6e6dff0503ff0503ff706f6c6bff6e6d6c6bff0503ff767503ff79786f69ff6e6d6a69ff776b6a69ff65040302ff76757265ff74706f65ff736d6765ff726c6b65ff726a6965ff686601ff686601ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w24,w3,w4,w7,w2,w1,w0,w5,w6],dL 0xcf02f07d,dS 0x1833020f1b1a2223032e2801042f422005,dH 0x7470ff7102ff7402ff756dff74706dff6d02ff7271ff7470ff7302ff6e6dff7271ff7003ff6fff6e6dff02ff6b66ff6c66ff6602ff6b66ff6b66ff6766ff0201ff0201ff6a6901ff0201ff0201ff0201ff0201ff0201ff0201ff68ff0201ff0201ff0201ff6766ff65),
([w61,w24,w3,w4,w2,w1,w0,w5,w6],dL 0x2f080,dS 0x180c762e01044f4e2f487542050f1b33220d2303022028,dH 0x6e6dff6e6d6aff6b6aff7b68ff7a68ff6968ff6e6dff797471ff6b6aff6968ff6665ff7865ff7065ff6665ff6665ff7501ff7401ff777601ff6801ff7101ff6501ff7501ff7401ff73ff7201ff7101ff7001ff6fff6e6dff6cff6b6a02ff6968ff67ff6665ff0201ff0201),
([w44,w24,w3,w4,w2,w1,w0,w5,w6],dL 0xd102f081,dS 0x1b18332e0104734e2f484742050f1a220d2303022028,dH 0x736cff7a7403ff6a03ff7903ff736c03ff6968ff7003ff786c03ff6b6aff6968ff6503ff7703ff6f65ff6665ff6665ff7401ff7301ff767501ff6801ff7001ff6501ff7401ff7301ff72ff7101ff7001ff6f01ff6eff6dff6c03ff6b6a02ff6968ff67ff6665ff0201ff0201),
([w9,w24,w3,w4,w2,w1,w0,w5,w6],dL 0x2f0d30cf058,dS 0x180c12282e0177050f1b23031f022420,dH 0x6b02ff6b04ff0402ff7469ff7302ff6904ff6c6b67ff7202ff6704ff6867ff7165ff7002ff6504ff6a6965ff6867ff0401ff0401ff6f6e01ff0401ff0401ff0401ff0401ff0401ff03ff0401ff0401ff0401ff6dff6c6bff04ff02ff6a69ff6867ff6665ff0401ff030201),
([w54,w4,w2,w1,w0,w31,w5,w6],dL 0xd60d503e0590d404900103f,dS 0x494a183b271b1a3d2e2d281f17012f030c021238200524,dH 0x760807ff76720804ff720704ff7b6d04ff7a6d04ff02ff7978766bff756c6b03ff747204ff6d6c0403ff77766901ff756a6901ff747204ff6d690401ff706b6901ff71650605ff73650605ff72060504ff6d670504ff716c6b65ff71706901ff6f6602ff01ff6e0402ff6d660402ff6c6b660302ff6a696601ff68676665),
([w17,w3,w4,w2,w1,w31,w5,w6],dL 0x16059020017036,dS 0x55183b0c270f1b12331a22541f2302032e2028014a0d49212f0504,dH 0x7a797776ff7f7403ff757403ff7e7d7970ff7c777670ff757403ff7b7a7971ff78777671ff757403ff73727170ff6e6d02ff6f6d02ff050302ff6e6d02ff6e6d02ff0403ff0403ff6c03ff0403ff650403ff660302ff696702ff6b6702ff6a0302ff696702ff696702ff6802ff67666501),
([w3,w48,w2,w1,w0,w5,w6],dL 0x180d704b01e03f04901600700203c,dS 0x2b1c180d032712022e2820171a040c1f3805,dH 0x756a0908ff767303ff75090803ff74680a05ff726a68090805ff73720503ff71670706ff70670706ff6f070603ff6f6867070605ff6d6c04ff6e6c04ff6c0403ff6d6c04ff6d6c04ff6b6502ff6a6502ff690302ff686502ff676502ff66650201),
([w179,w3,w2,w1,w0,w5,w6],dL 0x480d804b00704703f049030002036,dS 0x431c180c1a2f2712021f03172d2e2428200501,dH 0x76730908ff777207ff76720807ff756d0a04ff74736d090804ff726d0704ff716e0605ff706e0605ff6f6e0605ff6f6e6d060504ff6c6502ff6b6502ff666502ff666502ff666502ff686703ff6a6703ff696703ff686703ff686703ff66650201),
([w3,w4,w78,w1,w0,w5,w6],dL 0x490660da04b0d900704704d00400207d,dS 0x180f1a1c0d4927122e2428201f02173d0c010b05,dH 0x76750807ff747306ff747306ff7877680b0a09ff76750807ff747306ff726b03ff716b03ff6c6b03ff6c6b03ff6e6d0504ff706d0504ff6f6d0504ff6e6d0504ff6c6b03ff6a6502ff696502ff666502ff686502ff67650302ff66650201),
([w81,w3,w4,w1,w0,w5,w6],dL 0x490dc04b0db00703804d00300206e,dS 0x2b183b0f1a1c252e24222820172d27121f020501,dH 0x74730807ff786f06ff736f0806ff7776750a09ff74730807ff726f06ff6e6d0504ff716d0504ff706f6d0504ff6e6d0504ff6c6502ff6b6502ff666502ff666502ff666502ff6a6703ff696703ff686703ff686703ff686703ff66650201),
([w3,w4,w2,w180,w0,w5,w6],dL 0x310df04b0de00700603803f04d0020b7,dS 0x2b1c18271b121a2f032e2422201f0228172d0105,dH 0x77720908ff786d07ff776d0907ff767006ff72090806ff700706ff75746a0b0a04ff73726a090804ff716d07ff706b0604ff6c690503ff6f690503ff6e6d690503ff6c690503ff6b6a69050403ff686502ff676502ff666502ff666502ff666502ff66650201),
([w181,w3,w4,w2,w0,w5,w6],dL 0x660e104b0e000704803f04d0050020b5,dS 0x491c271b121a0d2e241f0228173d363518230c030105,dH 0x79750908ff7a7407ff79090807ff7877700b0a05ff767570090805ff74700705ff726f0604ff736f0604ff726f0604ff71706f060504ff6e6502ff6d6502ff6b6502ff6c6502ff6b6502ff6a6703ff686703ff686703ff696703ff686703ff6665030201),
([w3,w4,w2,w1,w0,w31,w5,w6,w21],dL 0x870d6006066012010086025,dS 0xf3b1c49271228201731012f04181f023805,dH 0x76ff080703ff6d01ff0301ff7502ff7401ff0301ff736bff6d6b01ff03ff01ff6901ff6d6903ff0603ff6901ff6703ff7201ff7167ff0501ff6701ff6703ff706fff7001ff0403ff040301ff6f6b01ff706f69ff6867ff650201ff6e65ff6d01ff6cff6b6a65ff696501ff686765ff6665),
([w182,w3,w4,w2,w1,w0,w5,w6],dL 0x43028002058,dS 0x183b274923320f24540d030c02281f172e052d,dH 0x403ff7472716eff0403ff7776716cff0403ff746e6d6cff75727169ff0403ff746e6b69ff736c6b69ff72716a67ff0403ff706f6e67ff6d6c6a67ff6b6a6967ff686502ff660302ff666502ff666502ff666502ff666502ff0403ff02ff0403ff0403ff0403ff670403ff66650201),
([w183,w3,w4,w2,w1,w0,w5,w6],dL 0xd60e403f04d03802b0020e3,dS 0x1c121f032e551a192f0220280517,dH 0x703ff080703ff720807ff0703ff726c08ff6d6a07ff0703ff716c0806ff6d6a07ff706f6906ff0703ff6e080504ff6d6a07ff68670504ff69686705ff070302ff6c650802ff6b0702ff6b6502ff6b6502ff6b650402ff02ff0703ff6a0703ff0703ff69070603ff6867050403ff66650201),
([w3,w4,w2,w1,w0,w5,w184,w6],dL 0xb601d08905902803e001,dS 0x2b183b4d274c232e314b2228174a0d030c021f2d200524,dH 0x703ff0703ff01ff7b6d07ff710703ff710703ff7a796b06ff75070603ff787203ff716d6c6bff776905ff690503ff767203ff716d6a69ff756b6a69ff70650402ff65040302ff74737265ff716d6765ff706c6b65ff706a6965ff6f6601ff686601ff686601ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w0,w5,w6,w185],dL 0x2c05902b03e0010e6,dS 0x332350222832311a490d030c021f19200524,dH 0x2ff060401ff060401ff0401ff0401ff706f01ff0604ff0401ff706f01ff6e6d6c6bff0604ff0401ff766f01ff6e6d6a69ff756b6a69ff65050403ff747101ff706f01ff736d6765ff726c6b65ff726a6965ff0201ff710201ff706f6601ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w50,w4,w2,w1,w0,w5,w27,w6],dL 0xe801d00e0e60020e504d001,dS 0xf4e3b4d274c0d1f2338052e312203022832013d202d24,dH 0x7b0504ff6a0503ff01ff6a0805ff6e0804ff7a6f03ff796a05ff73710704ff786f03ff75736e6dff776a0605ff74710604ff766f03ff75746e6cff74736d6cff6b6a0502ff727104ff706f0302ff6e676502ff6d6b6502ff6c6b6502ff6a0501ff690401ff660301ff02ff686601ff686601ff6766650201),
([w3,w4,w2,w1,w0,w5,w186,w6],dL 0x2804304d002021,dS 0x183b270f4923322e561a54030c02281f2d0d0124,dH 0x401ff0504ff02ff746701ff050401ff050401ff7877726cff0401ff0504ff746701ff76757269ff0401ff0504ff746701ff736c6b69ff726a6503ff6a040301ff71706f65ff6e6701ff6d6c6a65ff6b6a6965ff0201ff68660201ff0201ff67660201ff0201ff0201ff66650201),
([w3,w4,w2,w1,w0,w5,w6,w187],dL 0xea05b04c02b04d002,dS 0x1233235b2e55280f2d311a2f2b030c021f01201724,dH 0x1ff060503ff6f0503ff0503ff0503ff706f05ff0503ff0503ff706f05ff6e6d6c6bff0503ff767203ff79786f69ff6e6d6a69ff776b6a69ff67040302ff76737265ff75706f65ff746d6765ff736c6b65ff736a6965ff686601ff72686601ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w18,w3,w4,w2,w1,w20,w0,w5,w6],dL 0x34075010035,dS 0x1b0f1c490c122a53031f022805,dH 0x7170ff7104ff6f6e04ff7001ff6f01ff6e01ff0402ff0402ff6a69ff6dff6b67ff6c67ff6704ff6b01ff0402ff0201ff0201ff0201ff04ff6604ff0201ff0302ff0302ff0302ff0403ff6a03ff0302ff0403ff0403ff0403ff02ff040301ff6a6902ff6867ff660201ff65),
([w18,w3,w4,w2,w1,w33,w5,w6],dL 0x4d00103503300a,dS 0x4a183b0c270f1b12331a492f1f23020320192d0135550d54242204,dH 0x7a797776ff757403ff7f7403ff7e7d7970ff7c777670ff757403ff7b7a7971ff78777671ff757403ff73727170ff0503ff0503ff6f03ff0503ff0503ff6e6b01ff6d6b01ff040301ff6c6b01ff6c6b01ff670301ff6a6601ff686601ff690301ff686601ff686601ff67660201ff6501),
([w17,w18,w3,w4,w2,w1,w0,w5,w6],dL 0x21020,dS 0x1812323120780122050f1b1a1c2f0c031f02,dH 0x6b6aff6c02ff6a02ff7667ff6867ff6702ff6d6c65ff7565ff6502ff6665ff746cff736aff7202ff6867ff6665ff0201ff0201ff717001ff0201ff0201ff0201ff0201ff0201ff6fff0201ff0201ff0201ff6eff6d6cff6b6aff69ff6867ff6665ff02ff0201ff0201),
([w17,w18,w3,w4,w2,w1,w5,w6],dL 0x1020035,dS 0x183b0c270f1b12331a1f2302032e2028192d013555543a044a49212f22,dH 0x7d7c7a79ff81807c75ff7f7a7975ff7e7d7c76ff7b7a7976ff78777675ff737201ff747201ff737201ff737201ff716e02ff706e02ff6f6e02ff6f6e02ff0201ff6d6502ff6c6502ff6c6502ff6c6502ff6b0201ff6a02ff686601ff696601ff686601ff686601ff6701ff030201ff6665030201),
([w18,w3,w4,w2,w1,w0,w5,w6,w28],dL 0x78025035,dS 0xf1a2f1827120c1f39015b321c0d03022805,dH 0x76ff7501ff6a02ff7401ff6c6bff6a02ff7001ff7302ff7068ff6802ff6f01ff7202ff7167ff6702ff6f67ff02ff6602ff6a6601ff6602ff7001ff6f6601ff0302ff6c03ff0302ff6e6d03ff0302ff0302ff0302ff0302ff6c6bff6a02ff69ff6802ff6702ff660201ff65),
([w35,w18,w3,w4,w2,w1,w0,w5,w6],dL 0xec00b07b,dS 0x1c3b03791f2e280f1a0c2405230201,dH 0x736bff726cff736bff7202ff6b02ff716a02ff0302ff0302ff0302ff706f03ff6d69ff6e69ff6d69ff6d02ff0302ff0201ff0201ff0201ff6a6501ff6503ff0201ff6c01ff6b01ff02ff6a01ff030201ff6901ff68ff0302ff0302ff0302ff67ff66ff0302ff650301ff030201),
([w18,w3,w4,w7,w2,w1,w0,w5,w6],dL 0xe904b0210cd,dS 0x1833020f1b1a4923032e283c010d242005,dH 0x7470ff7102ff7402ff756dff74706dff6d02ff7271ff7470ff7302ff6e6dff7271ff700403ff6fff6e6dff02ff6b66ff6c66ff6602ff6b66ff6b66ff6766ff0201ff0201ff6a6901ff0201ff0201ff0201ff0201ff0201ff0201ff68ff0201ff0201ff0201ff6766ff65),
([w44,w18,w3,w4,w2,w1,w0,w5,w6],dL 0xea0870250ce,dS 0x1c1b182739015b0d050f1a5e2f23032028,dH 0x756f02ff746f03ff0403ff7302ff0403ff6702ff7202ff0403ff6a69ff6867ff6502ff0403ff6502ff6665ff6665ff6f0401ff0201ff717001ff0201ff0201ff0201ff6f01ff0201ff6eff0201ff0201ff0201ff6dff6cff6b0403ff6a6902ff6867ff02ff6665ff0201ff0201),
([w18,w3,w4,w2,w1,w0,w5,w6,w21],dL 0x870ea0860340250ed,dS 0x2712282e39013b1c0d181f02242005,dH 0x3ff060501ff6c02ff0201ff6d03ff6c02ff02ff0302ff0301ff6a02ff6801ff7302ff7268ff6802ff0301ff6601ff7102ff7066ff6602ff0301ff6968ff0402ff0403ff0402ff6f6e04ff0402ff0402ff0402ff0402ff6d03ff6c02ff6bff6a0201ff6968ff6766ff65),
([w3,w4,w2,w1,w20,w0,w5,w27,w6],dL 0x60f0010075001,dS 0x1b4b2b1e0c122a30222003400f010e0d3d021f2d28,dH 0x6d02ff79786dff03ff776aff7102ff716aff6d03ff0302ff7803ff7703ff6d03ff0503ff766f03ff716f03ff75ff7367ff6702ff7467ff6867ff7303ff6803ff0403ff040302ff7265ff716a65ff70ff6f6e65ff686765ff6d6602ff6cff6b6602ff6a6602ff660201ff6966ff686766ff6665),
([w17,w3,w4,w2,w1,w0,w5,w27,w6],dL 0xf0023020,dS 0x1a2218231b123a200f0c1f4e310d0302242d,dH 0x6e01ff7202ff76ff7202ff7501ff6b6aff7468ff7301ff6d02ff6802ff726e67ff6c01ff7102ff6702ff6c67ff0302ff0302ff6b03ff706f03ff0302ff0302ff6e6501ff02ff6502ff6502ff6d6501ff6c01ff0302ff0302ff0302ff6b6aff69ff6802ff6702ff66ff650201),
([w35,w3,w4,w2,w1,w0,w5,w27,w6],dL 0xf200b07b0f1,dS 0x1b0f2b4d791f24014c31220d230220282d3d,dH 0x7502ff76756dff03ff746bff6c02ff6c6bff0403ff040302ff7303ff6b03ff0301ff0301ff0301ff0301ff727101ff6867ff7002ff6e6d67ff6c6b67ff6703ff0301ff0302ff6fff0302ff0302ff6665ff6601ff0302ff0301ff030201ff6e6dff6c6bff6aff69ff6867ff6665),
([w3,w4,w7,w2,w1,w0,w5,w27,w6],dL 0x70030f10f30890010cd,dS 0x1a3b12312223031f2e280f010e0d3d2d2024,dH 0x6c01ff0403ff76ff756c69ff0701ff0403ff756cff7101ff0403ff7170ff0503ff060501ff7404ff0503ff0503ff6c05ff0501ff730403ff72ff7170ff6fff6d65ff6501ff6e65ff6665ff6d65ff6d65ff6665ff6c6701ff6bff6a6701ff696701ff6867ff6867ff670201ff6665),
([w3,w4,w2,w1,w82,w0,w5,w6],dL 0xd10f401404903f00403002f002068023,dS 0xf18271223322e311c2528192d22030c02351f012024,dH 0x7a750bff750b04ff720b04ff750b0a04ff72040201ff03ff796b09ff6c6b09ff6c0904ff6c090804ff78756807ff77726807ff6a0704ff68070604ff766b6a68ff75706501ff74737265ff716d04ff65050401ff706c6b65ff706a6865ff6f6703ff6e6703ff6d670301ff67030201ff6c6b6967ff6a696867ff67666501),
([w3,w4,w2,w1,w188,w0,w5,w6],dL 0x2100e03e059043001,dS 0x183b49271b122f231a030c02281f31050124,dH 0x6e6802ff747006ff680602ff0602ff680602ff01ff7675726cff6e6802ff747006ff0602ff73726905ff71680502ff706b0605ff69060502ff6f6c6b69ff6a650403ff6e680402ff6a650403ff65040302ff6d6c6a65ff6b6a6965ff0201ff680201ff0201ff67660201ff0201ff0201ff66650201),
([w54,w3,w4,w7,w2,w1,w0,w5,w6],dL 0x8904307d,dS 0x18121b22231f2e287e2d4f312f0302202401,dH 0x6c03ff746c6aff6a03ff7669ff6903ff7269ff746803ff7568ff6a03ff696803ff746cff0302ff73ff7269ff71ff6f66ff7066ff6766ff6f66ff6f66ff6766ff6c01ff6e6d01ff6a01ff6901ff6801ff0201ff6701ff6c01ff6bff6a01ff6901ff6801ff0201ff6766ff65)]
set_option maxHeartbeats 0 in
noncomputable def ptopD8p2 : List StD := [
([w3,w4,w7,w2,w1,w0,w5,w6,w98],dL 0xf604b0250cd,dS 0xf0d180c1202324f1a2223032e282420017f1917,dH 0x78ff0201ff727102ff7701ff727104ff770402ff0201ff7602ff757004ff6d02ff0201ff727102ff7404ff7302ff6e6dff0201ff727102ff700403ff6fff6e6dff02ff0201ff6b02ff6c69ff6902ff6b69ff6b69ff6a69ff68ff676501ff0201ff6665ff0201ff0201ff650201ff6665),
([w3,w4,w2,w1,w189,w0,w5,w6],dL 0x2c02f04d0020f7,dS 0x3b1a4f12330d23322e3122282d030c021f01201724,dH 0x777205ff720504ff746f04ff720504ff0504ff02ff797205ff78706c6bff746f04ff0504ff777205ff76757069ff746f04ff0504ff736b6a69ff726e0503ff71706503ff6f670403ff65050403ff6e6c6b65ff6e6a6965ff686602ff6d6602ff686602ff68660201ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w190,w0,w5,w6],dL 0x1d02100e05b05903e001,dS 0x1c3b1b271a122f232e282d030c021f01201724,dH 0x777304ff750604ff770604ff750604ff770604ff01ff767504ff736b0704ff716c0706ff0604ff75740504ff73720504ff716a0605ff69060504ff706b6a69ff6e650302ff6f650302ff67650302ff67650302ff6e6c6b65ff6e6a6965ff686601ff6d6601ff686601ff686601ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w0,w83,w6],dL 0xf80f908902108200e01d05903e001,dS 0xf2b1c3b180c1b271a0d021f032420282d1719,dH 0x777109ff76710907ff756f0a08ff747109ff736b0604ff726e6b070604ff71700905ff6f6d6c0805ff6e6d6c0705ff6d6c6b060504ff69680302ff69680302ff6a680302ff69680302ff69680302ff676501ff676501ff666501ff666501ff666501ff666501),
([w99,w3,w4,w7,w2,w1,w0,w5,w6],dL 0x870f605b07d,dS 0x18127d1b0f22231f1a281731322f0302202401,dH 0x6f6cff747303ff6f6c03ff7703ff6f6c03ff7169ff747303ff7603ff756a68ff716968ff747302ff0402ff72ff7169ff70ff6e03ff6f6c03ff6766ff6e66ff6e66ff6766ff6d03ff6c01ff6a01ff6901ff6801ff0201ff6701ff6bff0301ff6a01ff6901ff6801ff0201ff6766ff65),
([w3,w4,w2,w41,w0,w5,w6],dL 0x8210602303b10504d03e005004016,dS 0xf2b1b0d183330223f172d05030c1f470128,dH 0x76740a0906ff75746f0a0907ff73716f080706ff726903ff6a6903ff6a6903ff686702ff716702ff6f6702ff670302ff6e6501ff706501ff6f6501ff6a0301ff6e0201ff6d660504ff6c660504ff6b660504ff6a6903ff686702ff666501),
([w69,w3,w4,w2,w0,w5,w6],dL 0x10910802303b10704d03e004016006,dS 0x2b1b1a0d1c2712282e172d05011f02242018230c03,dH 0x7877750a06ff7978760907ff777675080706ff746b03ff736b03ff6c6b03ff726902ff716902ff6a6902ff690302ff706d0504ff6f6d0504ff6e6d0504ff6c6b03ff6a6902ff686501ff666501ff666501ff676501ff666501ff666501),
([w191,w3,w4,w2,w1,w0,w5,w6],dL 0xd02b10d02303b10c01800600410b01610a04d03e,dS 0x551827122322172d1b1a1c0c0302200501,dH 0x6c6b0bff75700aff6b0b0aff746d6908ff6c6b0bff70690a08ff736806ff720b06ff680a06ff71680806ff0e04ff0e04ff700a04ff0e04ff670604ff6f6d6502ff6e0b0201ff650a0201ff6a696508ff68650601ff670e04ff6d0d0c0aff6c6b0b0a09ff01ff6a690807ff68060503ff67040301ff66650201),
([w3,w4,w2,w1,w0,w5,w192,w6],dL 0x2904d03e10e028,dS 0x2b183b2a0f23322217572f0d030c121f01280537,dH 0x501ff0201ff03ff7874726dff0501ff0201ff7776726bff0501ff0201ff716d6c6bff75747269ff0201ff0201ff716d6a69ff736b6a69ff72676503ff0201ff0201ff716d6765ff6c6b6765ff6a696765ff70660403ff66040301ff6f660201ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w0,w5,w6,w193],dL 0x9211004d03e10f04c016,dS 0x332223592d311a2f0d030c0127051f28,dH 0x1ff070602ff0302ff0702ff0302ff6f6e06ff0702ff0302ff6f6e06ff736c6b6aff0302ff0302ff746e6606ff736c6866ff726a6866ff0301ff650301ff0201ff0201ff0201ff0201ff67050402ff710302ff706f6e67ff6d6c6967ff6b6a6967ff69686766ff650201),
([w66,w3,w16,w2,w1,w0,w5,w6],dL 0x11200501811101603e030,dS 0x2b0f0d1a442e17322d312f034724201f3f052801,dH 0x7775716fff7877716eff76756f6eff0705ff0705ff0705ff0704ff0704ff690704ff6c0504ff746a03ff736a03ff6b6a03ff6a060503ff01ff72716502ff706f6502ff6e676502ff6d650502ff6c6904ff6b6a03ff0501ff0501ff0501ff02ff690401ff680301ff6766650201),
([w3,w16,w2,w1,w0,w33,w5,w6],dL 0x11402300311304c04803001603e04d10a,dS 0x1a3013335423593720172d2822030c471f01420524,dH 0x79760aff786e01ff760a01ff736d0701ff760a01ff02ff77736b0706ff766b0a06ff6e0b01ff756d01ff6a6908ff760a08ff6e090801ff756d01ff746b6a06ff73650704ff726504ff710401ff6d0401ff650604ff0504ff70660302ff6f660302ff6e030201ff6d680201ff6c6b6866ff6a696866ff68676665),
([w34,w3,w16,w4,w1,w0,w5,w6],dL 0x11210100e031004030116003,dS 0xf5f183b0c1a253027122217322d31490328024647051f01,dH 0x7c77706eff726d05ff7b6d05ff7a79706cff78776e6cff766d05ff756b02ff756b02ff720502ff6c6b0802ff746a02ff736a02ff720502ff6a0702ff01ff71706506ff6f6e6506ff6d650605ff6c676506ff6b650602ff6a650602ff0501ff0501ff0401ff686601ff030201ff690201ff68676665),
([w3,w16,w4,w1,w0,w5,w22,w6],dL 0x2311211000310e10300e102,dS 0x1a0d3b71302259021732471f2d4c2f032801120561,dH 0x6f0605ff700604ff790504ff700806ff6b0805ff780804ff777006ff6f6e05ff766c04ff746b08ff690601ff690501ff750401ff740801ff6a690701ff730601ff720501ff650401ff676501ff650301ff02ff71706602ff6f6e6866ff6d6c6602ff6b686602ff6a686602ff69680201ff68676665),
([w3,w16,w4,w2,w8,w1,w0,w5,w6],dL 0x11911700d005114115,dS 0x3b1a0d1f28805957220220172d0105,dH 0x6c06ff6d0604ff6c6b04ff7302ff0602ff0604ff0602ff7202ff71ff04ff6d04ff6c04ff6b05ff7002ff7002ff0401ff0401ff6b01ff0401ff0401ff6f6e01ff6d01ff6c01ff6b01ff030201ff0201ff6aff69ff6865ff6765ff6665ff6665ff6665ff6665ff6665ff6665),
([w45,w3,w16,w4,w2,w1,w0,w5,w6],dL 0x11011411b11a,dS 0xf2b3b0c1b1c0d805957220220172d1a25031f280501,dH 0x7a72ff7904ff7404ff7803ff7704ff6a03ff767204ff757104ff746aff6803ff7201ff7101ff7001ff670301ff736701ff7201ff7101ff7001ff030201ff6fff6eff6d04ff6c04ff6665ff6603ff6665ff6501ff6501ff0403ff6bff6a03ff69ff6803ff670301ff030201ff6665),
([w10,w3,w16,w4,w2,w1,w0,w5,w6],dL 0x8200d04c0e411d,dS 0x1b68235755202d1a0d0c1f0501,dH 0x6a03ff7104ff6e6d04ff6803ff6e6aff706dff670403ff6e04ff706dff6f6704ff0401ff0301ff0301ff0301ff0301ff030201ff6e01ff6d0201ff0501ff03ff6cff6503ff6b65ff6504ff6665ff6504ff0301ff6501ff04ff6a03ff69ff6803ff6703ff0401ff030201ff6665),
([w3,w4,w2,w194,w1,w0,w5,w6],dL 0x11203804801e11f11e03f059,dS 0x1c1b1a0f680d2f180c230327126b2e28172d38024601200524,dH 0x7d7c7b7aff797707ff787707ff76730806ff75730806ff73080706ff0705ff0705ff01ff7473070605ff72690402ff71690402ff6a690402ff70690402ff6a690402ff6e650301ff6f650301ff67650301ff6e650301ff67650301ff6e696503ff6d660201ff6c660201ff68660201ff68660201ff6b660201ff6a696866ff68676665),
([w195,w3,w4,w2,w1,w0,w5,w6],dL 0x8b03811204812212105903f028,dS 0x2b1b18270d44301724220302200105,dH 0x901ff73726a08ff0901ff71690706ff0901ff6f6a6908ff706809ff680901ff6f680908ff69680906ff6e670403ff0901ff6b6a6704ff6d696704ff6d090403ff6c650302ff0901ff6a666502ff69666503ff68650903ff6b676506ff0901ff02ff6a090801ff69070601ff68050201ff67040301ff6665030201),
([w196,w3,w4,w2,w1,w0,w5,w6],dL 0x4a04812512405903f02b,dS 0xd1a0c1c2212232e282a2d240302200105,dH 0x701ff0701ff75747271ff0701ff73726906ff716f6906ff0701ff70680502ff6c680502ff6f69680602ff670701ff6e6707ff6a6707ff6d6707ff6c070502ff0701ff6b650302ff66650302ff69666503ff68666503ff6a6707ff02ff0701ff0701ff69070601ff68050201ff67040301ff6665030201),
([w3,w4,w2,w85,w1,w0,w5,w6],dL 0x12711203b01804700312601604d03e,dS 0x1a1b541c180c0327122e28172d021f01200524,dH 0x7776740aff767508ff75740a08ff73710907ff72710907ff71090807ff0806ff0806ff01ff7271080706ff706905ff6f6905ff6a6905ff6a6905ff6a690504ff6d6503ff6e6503ff676503ff6d6503ff67650301ff6d6a6965ff6c660201ff6b660201ff68660201ff68660201ff68660201ff6a696866ff68676665),
([w3,w4,w2,w1,w0,w5,w197,w6],dL 0x2900301604d02803e,dS 0x2b183b0f2a23442230172d31562f0d030c121f01200524,dH 0x602ff0602ff01ff7b79786dff0602ff0602ff7a79786bff0602ff706f02ff746d6c6bff776905ff690502ff6f0502ff746d6a69ff766b6a69ff756504ff65040201ff6f650201ff746d6765ff736c6b65ff736a6965ff72660301ff66030201ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w0,w5,w6,w198],dL 0x8912900d01811204700301604d02b03e,dS 0x5b5a33232e22281732582d311a2f0d030c271f01200524,dH 0x1ff6f0b0a02ff726f0a02ff6d0902ff7b7202ff706f6e6dff6b080702ff7a7202ff706f6c6bff766d6c6bff690502ff0605ff796f690605ff766d6a69ff786b6a69ff65040201ff72650201ff77706f65ff766d6765ff756c6b65ff756a6965ff66030201ff74737266ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w56,w3,w4,w7,w1,w0,w5,w6],dL 0x11208900304711e,dS 0x68183b202417320f2d311a2f0d05030c1f4746280201,dH 0x74737170ff7a74736eff71706f04ff7978736bff71706c04ff6e6c6b05ff6a6902ff690402ff0302ff6a6902ff0201ff0201ff0201ff0201ff77760201ff75747365ff72717065ff6f6e6d65ff6d6c6b65ff6a6902ff0201ff0201ff0201ff0201ff0201ff6802ff6701ff66650201),
([w61,w56,w3,w4,w1,w0,w5,w6],dL 0x4708b121004,dS 0x2b183b2217320f1a312f0d0503010c611233201f4702,dH 0x737203ff7a757470ff737203ff7978746cff737203ff77706e6cff0402ff0402ff0402ff0402ff7675746dff737203ff71706f6dff6f6e6d6cff0402ff0402ff0402ff0402ff0402ff01ff6b6a02ff0301ff6903ff660301ff676601ff680201ff676601ff650201),
([w10,w56,w3,w4,w2,w1,w0,w5,w6],dL 0x700d11d,dS 0x1b183368556220172d02281a1c0d0c032a1f0501,dH 0x6d6cff7802ff6c02ff7769ff6a69ff6902ff686702ff7602ff7574ff686702ff0201ff0201ff7401ff0201ff737201ff7165ff7065ff6502ff6665ff6502ff0201ff0201ff0201ff0301ff0201ff6fff6eff0201ff02ff6d6cff6bff6a69ff686702ff0201ff6665ff0201),
([w199,w4,w2,w1,w0,w5,w6],dL 0x4c12d04b12c04802f049004030008002,dS 0x2b1b1a1c180c0d030612026b2e422028172d0105,dH 0x76750908ff7877720b0a06ff767572090806ff74710705ff73710705ff737271070605ff706d04ff6f6d04ff6e6d04ff6e6d04ff6a6903ff6c6903ff6b6903ff6a6903ff6a690302ff686501ff676501ff666501ff666501ff666501ff666501),
([w86,w4,w2,w1,w0,w5,w6],dL 0x4c12f12e04802101d00403005d001,dS 0x2b1b1a1c180c0d032712021f302428172d0501,dH 0x7675740a0908ff7776710a0906ff7574710806ff73700705ff72700705ff727170070605ff6f6c04ff6e6c04ff6d6c04ff6d6c04ff6a6903ff6b6903ff6a6903ff6a6903ff6a690302ff686501ff676501ff666501ff666501ff666501ff666501),
([w3,w4,w200,w2,w1,w0,w5,w6],dL 0x3804803001a,dS 0x1b1a5f180f1c032b27120c4602282420172d0105,dH 0x78777473ff767104ff767104ff75746e03ff73726e03ff72710403ff706c01ff6f6c01ff6c0401ff6e6c0301ff0401ff0401ff02ff6e040301ff6d6c01ff0201ff0201ff0201ff0201ff6b6901ff6a690201ff686501ff676501ff666501ff666501ff666501ff666501ff666501),
([w3,w4,w2,w1,w0,w5,w201,w6],dL 0x13004e00410204b028059,dS 0xf3b7127226b23172d4c332f0d030c024601280537,dH 0x70602ff790602ff01ff797806ff0602ff0602ff797806ff0602ff776f02ff756d6c6bff766905ff690502ff690502ff756d6a69ff74736b69ff67650401ff67040201ff6f670201ff6d676501ff6c6b6765ff69676504ff726603ff66030201ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w0,w5,w6,w202],dL 0x4a03001a,dS 0x186a0f1a1c0c0d0322126402204428172d0105,dH 0x2ff0301ff767503ff0301ff767503ff7473716fff0301ff77767570ff74737270ff7271706fff6d6c01ff6d6c01ff6e6c01ff6d6c01ff6d6c01ff6b690201ff0201ff0201ff0201ff6a6901ff6a6901ff686501ff686501ff676501ff666501ff666501ff666501ff666501),
([w30,w3,w47,w2,w1,w0,w5,w6],dL 0x48136059135016030,dS 0x2b0f0d1a27126b17322d31052f48023528442e233f202401,dH 0x7b797472ff7c7b7470ff7a797270ff0603ff0603ff0603ff786e05ff776e05ff766e05ff0603ff0602ff0602ff0602ff01ff760502ff75746504ff73726504ff71706504ff6f6903ff6e6d6504ff6d6c0402ff6b6601ff6a6601ff676601ff690301ff02ff680201ff67666501),
([w57,w30,w3,w2,w1,w0,w5,w6],dL 0x1a0190cc137059030016,dS 0x1c1b1a0f2b0d180c172d3725232442300302012820,dH 0x79787776ff756e06ff746e06ff736905ff726905ff690605ff0704ff0704ff0704ff0704ff716707ff706707ff670706ff670705ff670704ff0702ff6f6b02ff6e6b0602ff6d0502ff01ff6c6b02ff6a6601ff6a6601ff02ff69660501ff680401ff67660301ff650201),
([w30,w3,w4,w2,w8,w1,w0,w5,w6],dL 0x11904c00513801a00b049,dS 0x3b1a0d0c6b02283231050f332b1f01,dH 0x6807ff6707ff726867ff7302ff0702ff0702ff070602ff7202ff71ff70ff6c02ff6b02ff6f6eff6f6eff6f6e03ff6904ff6804ff6704ff6d02ff040302ff6d02ff6c02ff6b02ff6a6502ff6a65ff6a6503ff6a65ff6a0402ff6904ff6804ff6704ff0501ff040301ff66ff02ff650201),
([w45,w30,w3,w4,w2,w1,w0,w5,w6],dL 0xb04913013a01a139,dS 0x1b12282d33821f0f1a250d036b020105,dH 0x74706dff0403ff6a03ff0403ff6f03ff6a06ff0403ff730603ff6867ff6867ff7204ff700401ff6a01ff7206ff7206ff0403ff7103ff666506ff6665ff6665ff650601ff6d01ff7001ff6b01ff6f01ff6eff06ff060501ff6d0403ff6cff6b6aff69ff686702ff0201ff666502ff0201),
([w9,w30,w3,w4,w2,w1,w0,w5,w6],dL 0x4b03108902313b,dS 0x1c18123201030f5f232202,dH 0x302ff6c6802ff6f04ff6e67ff0302ff6a02ff0403ff6d02ff6502ff0403ff0201ff0401ff6801ff0201ff0201ff6c69ff0302ff6b02ff6a67ff0403ff0201ff6901ff030201ff680201ff6701ff02ff03ff0501ff0302ff04ff66ff0302ff650402ff040301ff0302ff030201),
([w203,w3,w4,w2,w1,w0,w5,w6],dL 0x4803b01e01604d03e,dS 0x1b1a8454180c270f12338323172d031f0224200501,dH 0x79787270ff776f05ff766f05ff756b06ff746b06ff6b0605ff73726904ff71706904ff6f690504ff6e6b06ff0603ff0603ff0603ff6b0603ff0603ff6d650201ff6c650201ff65050201ff65060201ff6a696665ff0603ff0605ff0605ff01ff6b0605ff6a69060504ff68670301ff66650201),
([w3,w4,w2,w1,w0,w5,w204,w6],dL 0x2901e04d03e13c028,dS 0x2b6e3b270f234432223017562f0d1e0c021f01200524,dH 0x601ff0201ff03ff7a76736dff0601ff0201ff7978736bff0201ff0201ff726d6c6bff77767369ff69060501ff0201ff726d6a69ff756b6a69ff74736503ff0201ff0201ff726d6765ff716c6b65ff716a6965ff70660403ff66040301ff6f660201ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w0,w5,w6,w205],dL 0x14114003b11201e04d03e13d02b,dS 0x1233232e22285a2d311a2f0d180c021f01200524,dH 0x3ff6f090801ff0201ff6d0701ff0201ff706f6e6dff0201ff0201ff706f6c6bff746d6c6bff69060501ff0201ff78776f69ff746d6a69ff766b6a69ff0201ff0201ff75706f65ff746d6765ff736c6b65ff736a6965ff66040301ff72660201ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w32,w3,w47,w4,w2,w0,w5,w6],dL 0x48006142005,dS 0x682712332517320f2d311a2f0d02051f036e232453480c01,dH 0x76757372ff7c767570ff73727170ff7b76756dff7a79726dff78706f6dff0402ff0402ff0402ff0402ff0402ff0402ff0402ff0402ff01ff77767565ff74737265ff71706e65ff6f6e6d65ff0402ff6c0402ff6b6601ff676601ff0301ff6a6601ff690201ff680201ff67666501),
([w10,w3,w47,w4,w2,w1,w0,w5,w6],dL 0x4811d,dS 0x5c2b271220405a5684036b28172d350f1a1c0d0c6e1f020501,dH 0x6d6cff7d7775ff6d6cff6a69ff6a69ff7c75ff7b67ff7a67ff6867ff6867ff7701ff7601ff7501ff797801ff6701ff7701ff7601ff7501ff74ff7301ff72ff7165ff7065ff6665ff6665ff6665ff6501ff6f01ff6eff6d6cff6bff6a6902ff6867ff0201ff0201ff6665),
([w87,w4,w2,w1,w0,w5,w6],dL 0x4c14402114300e04700503a0300af001,dS 0x2b1b1a0d0e180c1206022303302428172d0501,dH 0x7675730b0a08ff7776740b0a09ff7574730908ff726c05ff716c05ff6d6c05ff6f6e0706ff706e0706ff6f6e0706ff6d6c0504ff6a6903ff6b6903ff6a6903ff6a6903ff6a690302ff686501ff676501ff666501ff666501ff666501ff666501),
([w206,w4,w2,w1,w0,w5,w6],dL 0x4c14604b02f14503f047005060030032002,dS 0x2b1b1a0d0e181e1206025d032e422028172d0501,dH 0x76740a08ff7877750c0b09ff7675740a0908ff736d05ff726d05ff6e6d05ff706f0706ff716f0706ff706f0706ff6e6d0504ff6a6903ff6c6903ff6b6903ff6a6903ff6a690302ff686501ff676501ff666501ff666501ff666501ff666501),
([w57,w3,w2,w1,w20,w0,w5,w6],dL 0x1b01e01a14a030149059016,dS 0x1a0d0f372b1841122a17322d312f4224023020033f012805,dH 0x7c7a7270ff786f08ff7b6f08ff7a6d04ff796d04ff780804ff776905ff766905ff766905ff01ff74726c06ff75706c06ff746f6c06ff74070604ff6c690605ff73726502ff71706502ff6f676502ff6e6d04ff69676502ff6c676502ff686601ff6b6601ff02ff6a0401ff69660301ff686601ff6766650201),
([w23,w3,w4,w2,w20,w0,w5,w6],dL 0x11900d01a05514c10014b,dS 0xd0f822b122017322d312f5d23022a180c1f283f03055301,dH 0x7b7507ff750706ff7c7206ff7b700703ff7a7003ff790603ff6f6e02ff786e02ff6f6e02ff6e0302ff0503ff0503ff690503ff7703ff6a0302ff76756504ff74736504ff72676504ff71700403ff6f6e02ff69670403ff6d6602ff686602ff686602ff6c0302ff6b02ff6a696601ff68676665),
([w3,w4,w2,w1,w20,w0,w5,w22,w6],dL 0x13a14e14d00401101a,dS 0xf1a2f332b181e1b0212740d572220033f280105,dH 0x60501ff7871ff77ff746bff7601ff6d6bff7104ff0401ff756cff746bff7369ff6901ff7269ff6d6b69ff01ff716f01ff70ff6f6e01ff6d01ff0301ff6901ff686701ff6867ff6c01ff6b01ff6aff6901ff6867ff0201ff6665ff0201ff0201ff650201ff6665ff6665ff6665),
([w3,w4,w2,w1,w88,w0,w5,w6],dL 0x4c15002814f00d005030014038034,dS 0x1b0f1c1827122e28172d492b035302012005,dH 0x76750a09ff760a0902ff746b02ff750a0902ff74080702ff04ff736905ff6a6905ff6a0502ff6a0502ff726806ff716806ff680602ff680602ff69680605ff6f6602ff706602ff6b660402ff66040201ff6f6602ff6f6602ff6e650301ff6d650301ff6c6b02ff67030201ff6a696765ff68676501ff67666501),
([w207,w3,w4,w2,w1,w0,w5,w6],dL 0x14e04e03800508903004b028,dS 0x1b37280c1f0f0522030220012d,dH 0x6c0701ff716c07ff0701ff6c0705ff070501ff6e6905ff710704ff070401ff6d6804ff680504ff6c0803ff080301ff706f03ff6e0503ff6d0403ff6c0702ff070201ff6b6502ff650502ff6b0402ff6b0302ff080701ff03ff6a070601ff690501ff680401ff670301ff66650201),
([w64,w3,w4,w2,w1,w0,w5,w6],dL 0x11900504a02b,dS 0x12443f2d311a2f0d035301021f323017,dH 0x201ff0201ff706f6e6dff0201ff6c6b03ff6c6b03ff0201ff746804ff696804ff6b690403ff660201ff726602ff6d6602ff736602ff726602ff0201ff71706f65ff6e6d6a65ff6c6b6a65ff6a696865ff666502ff6701ff0201ff0201ff0201ff0201ff660201ff650201),
([w9,w3,w4,w2,w1,w20,w0,w5,w6],dL 0x4b02302801613b,dS 0x52181e122a1c0d20172d1b1a2286031f02280501,dH 0x6e04ff6e04ff787372ff6e01ff0403ff0401ff776aff7604ff6a04ff04ff7468ff7504ff6804ff7401ff6968ff0401ff736701ff726701ff71ff0401ff0401ff7065ff6f04ff6504ff0501ff6665ff6665ff0401ff6e04ff6dff6cff040301ff6b6aff6968ff670201ff6665),
([w3,w4,w2,w1,w208,w0,w5,w6],dL 0x8215302315200513801a03b01e04d034016,dS 0x1b1c1827121f232e28172d22030c02050120,dH 0x76750b0aff766b0c05ff750a05ff760c0b05ff750a0905ff01ff746908ff6a6908ff6b0805ff6a070502ff73680604ff72680604ff68060504ff68060504ff71706968ff6e6501ff6f6501ff6b650201ff650201ff6e6501ff6e6501ff6d660302ff6c660302ff6b676603ff67660302ff6a696766ff68676602ff66650201),
([w3,w4,w2,w1,w0,w5,w209,w6],dL 0x2901e01604d02803e,dS 0x2b6e3b270f2322172d31572f0d1e0c021f01280537,dH 0x602ff0602ff01ff7977756dff0602ff0602ff7877756bff0602ff0602ff736d6c6bff76756905ff69060502ff706f02ff736d6a69ff746b6a69ff676504ff67040201ff6f670201ff736d6765ff6c6b6765ff6a696765ff72660301ff66030201ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w0,w5,w6,w210],dL 0xbd01e04d03e04c016,dS 0x59123322232032582d311a2f0d180c0102051f28,dH 0x1ff0602ff0602ff0602ff0602ff6f6e6d6cff6a0602ff6a0602ff6b6a06ff6b6a06ff66060502ff787102ff77766e66ff756c6866ff746a6866ff73650201ff710201ff0201ff0201ff0201ff0201ff67040302ff727102ff706f6e67ff6d6c6967ff6b6a6967ff69686766ff650201),
([w58,w3,w2,w1,w0,w33,w5,w6],dL 0x615703e04d04c156047016,dS 0x303b1a5412333f230f2d28480c32372022021f42012405,dH 0x79736e04ff757103ff7b7103ff6e6b0403ff786b03ff01ff7a6f6e04ff7976706fff71080703ff786b03ff736e6904ff77766902ff757103ff6b6a0302ff746f6a69ff736e650604ff72650605ff71060503ff6b670503ff706f6765ff6a696765ff6e660401ff6d6601ff6c0301ff6b660301ff02ff6a69660201ff68676665),
([w58,w3,w4,w2,w8,w0,w5,w6],dL 0x515803015600611201d115,dS 0x1a0f696e27121f233017322d31490c4828181e225302010305,dH 0x7d7c7371ff73706a05ff7b716a05ff7a6e04ff6f6e04ff0804ff79736803ff78716803ff776a680705ff766e04ff756d01ff756d01ff6d6a0501ff060401ff6d680301ff74736502ff72716502ff706a6705ff6f6e04ff68676502ff6d670201ff6c6601ff6b6601ff6a660501ff690401ff68660301ff02ff6766650201),
([w3,w4,w211,w2,w1,w0,w5,w6],dL 0x6018038047142049059,dS 0x1b1a680d0f1233252a022e28172d033801200524,dH 0x78777472ff767105ff757105ff0706ff0706ff0706ff74706f04ff73726f04ff716f0504ff6a0706ff0605ff0605ff01ff6a060503ff706f060504ff6d650301ff6e650301ff67650301ff6d6a6503ff6d650301ff67650301ff6c660201ff6b660201ff68660201ff6a686601ff68660201ff69660201ff68676665),
([w3,w4,w2,w1,w0,w5,w212,w6],dL 0xad006112047159049028059,dS 0x2b0f1b18277122824430172d4d1a2f0d030c021f01200524,dH 0x802ff0802ff01ff7c7b7a6dff0802ff706f02ff796b07ff6c070302ff6f6c0302ff766d6c6bff78690605ff6a060502ff776f02ff766d6a69ff756b6a69ff74650401ff65040201ff6f650201ff6d676501ff736c6b65ff736a6965ff72660301ff68030201ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w0,w5,w6,w213],dL 0x4a04700601815b04902b059,dS 0x6a1233222e6e2817663b2d311a2f0d0353021f01200524,dH 0x1ff0802ff0802ff0802ff0802ff706f6e6dff08060502ff0605ff0605ff0605ff6a080702ff7b7202ff7a796f69ff786d6a69ff6b6a0605ff65040201ff72650201ff77706f65ff6d676501ff76756b65ff756a6965ff68030201ff74737266ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w66,w3,w4,w2,w13,w0,w5,w6],dL 0x4701604901815e11115d,dS 0x2b1b221c18170f2d1a0d03530c1f285d052301,dH 0x7674716fff7776716eff75746f6eff736c03ff6d6c03ff6d6c03ff0703ff0703ff0703ff05ff0401ff0401ff0401ff060301ff0401ff72716505ff706f6505ff6e676505ff6d6c0503ff6a670503ff0401ff0401ff0401ff660401ff6b0301ff6a660201ff6901ff68676665),
([w9,w66,w3,w4,w2,w1,w0,w5,w6],dL 0x2802313b,dS 0x521e27121c172d3b0d1f28051b1a220302242001,dH 0x6c02ff6c02ff787470ff716c69ff7702ff6902ff7668ff7502ff6802ff6f68ff0201ff746601ff6766ff0201ff0201ff7365ff7202ff6502ff6d65ff6d65ff0201ff7101ff030201ff700201ff02ff6f01ff6eff6d01ff6c02ff6bff6aff6902ff6802ff676601ff6502ff030201),
([w3,w4,w2,w1,w0,w5,w214,w6],dL 0x2901e15f01604d02803e,dS 0x183b2b270f25235428172d72562f0d030c021f01200537,dH 0x702ff0502ff01ff7a79776dff0502ff0502ff7b7a776bff0702ff0502ff796d6c6bff78776906ff69070602ff6f0502ff766d6a69ff756b6a69ff736504ff67040201ff6f670201ff746d6765ff736c6b65ff736a6965ff72660301ff66030201ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w0,w5,w6,w215],dL 0x16216108201a01e16002b04d03e038016,dS 0x123323285517735b2d311a2f0d030c0102051f20,dH 0x1ff6e0b0a02ff0605ff0605ff060502ff6d6c02ff6a0902ff0605ff6f6e6b6aff746c02ff66080702ff71660605ff78776e66ff746c02ff766a6866ff75650201ff0201ff0201ff740201ff0201ff0201ff67040302ff73727167ff706f6e67ff6d6c02ff6b6a6967ff69686766ff650201),
([w3,w25,w4,w2,w8,w1,w0,w5,w6],dL 0x160038115,dS 0x3b030f1a1c0d27121f202122460224172d053801,dH 0x7574ff7802ff7402ff7876ff7574ff7702ff7603ff7574ff73ff02ff726bff716bff6b02ff706bff706bff0201ff0201ff6f6e01ff0201ff0201ff0201ff0201ff0201ff6dff0201ff0201ff6c6bff6aff6965ff6865ff6665ff6665ff6665ff6665ff6765ff6665),
([w45,w3,w25,w4,w2,w1,w0,w5,w6],dL 0x16203811a,dS 0x3b1e1220215b7222534624172d380f1a250d031f020501,dH 0x766dff7b6d03ff6a03ff7b6d03ff7303ff7a73ff766d03ff7903ff6867ff6867ff7601ff7501ff787701ff7301ff6701ff7601ff7501ff74ff7301ff7201ff71ff7003ff6f03ff6665ff6665ff6665ff6501ff6e01ff6d03ff6cff6b6a02ff69ff6867ff0201ff0201ff6665)]
set_option maxHeartbeats 0 in
noncomputable def ptopD8p3 : List StD := [
([w60,w3,w25,w4,w2,w1,w0,w5,w6],dL 0x38163,dS 0x8a271220215b5622894624172d383b1a1c0d2b031f020501,dH 0x6d6cff6b6aff6b6aff7c7774ff6d6cff6b6aff7b67ff7a67ff6867ff6867ff7701ff7601ff797801ff7401ff6701ff7701ff7601ff75ff7401ff7301ff72ff7165ff7065ff6665ff6665ff6665ff6501ff6f01ff6eff6d6cff6b6a02ff69ff6867ff0201ff0201ff6665),
([w10,w3,w25,w4,w2,w1,w0,w5,w6],dL 0x3816416011d,dS 0x182712208b24172d1a1c0c031f020501,dH 0x6b02ff0402ff6b04ff7402ff6a69ff6904ff7302ff7267ff6704ff6867ff0401ff0401ff717001ff0401ff0401ff0401ff0401ff03ff0401ff0401ff6fff6e02ff6d65ff6504ff6665ff6665ff0401ff0401ff04ff6c6bff02ff6a69ff6867ff0401ff030201ff6665),
([w49,w4,w2,w1,w0,w5,w6],dL 0x16704c16604804700e01d00703003d001,dS 0x1b1a2b2218032712020f370d0c241f172d0501,dH 0x77766e0b0a09ff756c04ff746c04ff736b0805ff726b0805ff726c0504ff71690706ff70690706ff6f6c0604ff6f6b69070605ff6e6a03ff6d6a03ff6c0403ff6b6a03ff6a690302ff686501ff676501ff666501ff666501ff666501ff666501),
([w216,w4,w2,w1,w0,w5,w6],dL 0x4816804b00704703f049030033002,dS 0x390e180c1a2f2712021f032e242028172d0501,dH 0x76730908ff777207ff76720807ff756d0a04ff74736d090804ff726d0704ff716e0605ff706e0605ff6f6e0605ff6f6e6d060504ff6a6903ff6c6903ff6b6903ff6a6903ff6a690302ff686501ff676501ff666501ff666501ff666501ff666501),
([w59,w3,w2,w1,w0,w33,w5,w6],dL 0x16903e04d165048047016,dS 0x1a555418270f12334423172d280c37202203021f42012405,dH 0x7c777507ff700704ff75700704ff7b6c04ff7a6c04ff01ff79776b03ff756f6b03ff747004ff6c6b0403ff78776902ff76756902ff747004ff6c6a0402ff736b6a03ff72650605ff71650605ff70060504ff6c670504ff6f6b6703ff6a696765ff02ff6e6601ff6d0401ff6c660401ff6b660301ff6a69660201ff68676665),
([w3,w4,w217,w1,w0,w5,w6],dL 0x16b04c03404816a00702f05900403011e,dS 0x1b1a550d18030c1c22271230172d2f05011f022824,dH 0x7978720b0a07ff776b06ff766b06ff75730908ff747372090807ff716b06ff706703ff6f6703ff686703ff686703ff666502ff6e6502ff666502ff666502ff650302ff6d690504ff6c690504ff6b6a690504ff6a690504ff686703ff66650201),
([w218,w3,w4,w1,w0,w5,w6],dL 0x16d04c11204816c00703f059030116003,dS 0x1b1a2b5418030c1c2522442e3f172d0501202427121f02,dH 0x7b7a740b0a07ff797206ff787206ff77750908ff767574090807ff737206ff716903ff706903ff6a6903ff6f6903ff6e6b0504ff6d6b0504ff6c6b0504ff6c6b0504ff6a690302ff686501ff676501ff666501ff666501ff666501ff666501),
([w3,w4,w2,w1,w0,w33,w5,w22,w6],dL 0x13a16911200414d02301101a,dS 0x1a3354180c1b2457202203120105,dH 0x80701ff6d03ff72ff6d03ff0301ff7104ff6d6903ff0301ff7069ff01ff6f68ff6801ff6e03ff0603ff6803ff6d6701ff03ff6703ff0501ff6703ff686701ff0401ff6c0403ff6b01ff6aff6901ff6801ff6703ff0201ff6665ff0201ff650201ff6665ff6665ff6665ff6665),
([w3,w4,w2,w84,w0,w5,w6],dL 0x17204c047112171007006049059030115,dS 0xf1b2b1827121a225423442e0c1f172d0301052024,dH 0x7978730b0a07ff777106ff727106ff766905ff6d6905ff690605ff756c0908ff74736c090807ff727106ff706905ff6f6502ff6e6502ff666502ff6d650502ff6c6502ff6b670403ff6a670403ff68670403ff6968670403ff68670403ff66650201),
([w89,w3,w4,w2,w0,w5,w6],dL 0x17404c04717300702f059030142005,dS 0xd1b0f12331a2230172d2f0105282418230c03,dH 0x7673720a0907ff766d0906ff776d06ff7675740a0908ff7473720807ff716d06ff6a6903ff706903ff6a6903ff6a6903ff6f6b0504ff6e6b0504ff6d6c6b0504ff6c6b0504ff6a690302ff686501ff666501ff666501ff676501ff666501ff666501),
([w219,w3,w4,w2,w1,w0,w5,w6],dL 0x1690300b604808917505902f028,dS 0x181b0f30174a0522030224012d,dH 0x701ff700907ff090701ff716f0906ff0701ff6c6a07ff700905ff070501ff680705ff69680605ff6f6709080403ff0701ff6c6a07ff6e696704ff6e050403ff6d650302ff0701ff6c6a07ff6b696503ff6b050302ff6b67650402ff0701ff02ff6a0701ff69070601ff680501ff67040301ff6665030201),
([w220,w3,w4,w2,w1,w0,w5,w6],dL 0x4a11d05902f02b,dS 0xc12331a541f23020337282d49240117,dH 0x501ff0501ff72717068ff0501ff7472716cff706c6802ff0501ff7372716dff706d6802ff6f6e6d6cff670501ff6b6705ff6a6705ff6a6705ff6a6705ff0501ff69650302ff68666503ff66650302ff66650302ff67650502ff02ff0501ff0501ff0501ff0501ff67040301ff6665030201),
([w3,w4,w2,w1,w0,w5,w221,w6],dL 0x2901e17601604d02803e,dS 0x3b2b1b0f2523115430172d31572f0d030c021f012e0524,dH 0x702ff0702ff01ff797805ff0502ff0502ff7b7805ff0702ff0502ff7a6d6c6bff79780605ff69070602ff0502ff776d6a69ff766b6a69ff750504ff65040201ff6f650201ff746d6765ff736c6b65ff736a6965ff72660301ff66030201ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w0,w5,w6,w222],dL 0xe401e01604d02b03e,dS 0x5912332337551732582d311a2f0d030c021f01280524,dH 0x1ff0602ff0602ff6d0602ff6d0602ff6e6d06ff0602ff0602ff706f6c6bff756d06ff69060502ff7a7202ff79786f69ff756d6a69ff776b6a69ff65040201ff72650201ff76706f65ff756d6765ff6c6b6765ff6a696765ff66030201ff74737266ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w57,w3,w2,w1,w0,w5,w6,w28],dL 0x17901801e030176059016,dS 0x5b5a2b5933251f23422414321a2f0302203144012805,dH 0x1ff6e0403ff6e6903ff6d0704ff7a6f03ff6e6903ff73710604ff796f03ff6e6903ff78736d6cff74710504ff776f03ff766903ff75746d6bff74736c6bff727104ff706f0302ff6e690302ff6d676502ff6c676502ff6b676502ff6a0401ff660301ff690301ff02ff686601ff686601ff6766650201),
([w3,w4,w2,w1,w0,w5,w223,w6],dL 0x17c04e08904717b17a04b028059,dS 0xf3b27222328172d4e1a4a0d030c021f01200537,dH 0x90802ff0502ff01ff787708ff0502ff0502ff787708ff0802ff0502ff756d6c6bff766907ff6a070602ff6f0502ff756d6a69ff746b6a69ff73650401ff67040201ff6f670201ff6d676501ff736c6b65ff736a6965ff726603ff68030201ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w0,w5,w6,w224],dL 0x2b04a05903003b,dS 0x8c1233542328174f0f2d311a4922030c0102051f20,dH 0x2ff0401ff0504ff050401ff050401ff766c01ff0401ff0504ff6f6e6b6aff766c01ff0401ff797104ff78776e66ff766c01ff756a6866ff74650201ff0201ff0201ff6d650201ff0201ff0201ff69040301ff73727167ff706f6e67ff6d6c01ff6b6a6967ff69686766ff650201),
([w23,w17,w3,w4,w2,w1,w0,w5,w6],dL 0x17e0cc14c,dS 0x1b1c227902172d010f1a232405031f28,dH 0x736bff74726cff73726bff6c6a02ff736a02ff7202ff0302ff0302ff0302ff717003ff0201ff0201ff0201ff6a01ff6503ff6f68ff6e68ff6d68ff6d6a02ff0302ff0201ff6c01ff6b01ff02ff6a0201ff030201ff69ff6801ff0302ff0302ff0302ff67ff66ff650301ff0302ff030201),
([w17,w3,w4,w2,w1,w0,w5,w22,w6],dL 0x13a17c14d03102317e,dS 0x1b180c3a20172d330d0312240501,dH 0x60501ff7202ff03ff7202ff0201ff6b03ff7169ff6901ff7002ff6902ff0301ff02ff0302ff6802ff0301ff0402ff0402ff0403ff6f6e04ff0402ff0402ff6d65ff6601ff6c02ff6502ff6665ff0301ff0402ff0402ff0402ff6b03ff6aff6902ff680201ff67ff6665),
([w17,w3,w4,w2,w8,w1,w0,w5,w6],dL 0x17d04c03b138,dS 0x3b030f1a1c5427123a20172d2b1f02240501,dH 0x7372ff7602ff7202ff7674ff7372ff7502ff740403ff7372ff71ff02ff7068ff6f68ff6802ff6968ff6968ff0201ff0201ff6e6d01ff0201ff0201ff0201ff6c65ff6b65ff6502ff6665ff6665ff6665ff0201ff0201ff0201ff6aff0201ff0201ff6968ff67ff6665),
([w45,w17,w3,w4,w2,w1,w0,w5,w6],dL 0x17c13a023139,dS 0x1b0c123a201c4e0d240f1a83221f020501,dH 0x756f02ff0403ff706f03ff0403ff7402ff6a69ff0403ff7302ff6702ff6867ff0201ff6f0401ff727101ff0201ff0201ff0403ff706f02ff6502ff6665ff6665ff0201ff0201ff6f01ff6eff0201ff0201ff6dff0201ff6c0403ff6bff6a6902ff02ff6867ff0201ff6665ff0201),
([w3,w4,w2,w8,w1,w0,w5,w100,w6],dL 0x17f04c023138,dS 0x1a18030f31560d2712202c2b2e021f172d0105,dH 0x201ff737202ff77ff6c04ff6c01ff737204ff7604ff0201ff737202ff7502ff740403ff0201ff737202ff71ff02ff7069ff0201ff6f02ff6a02ff6a69ff6a69ff0201ff6eff6d6b01ff6c6b01ff0201ff6b0201ff6a69ff6865ff6665ff6765ff6665ff6665ff6665ff6665ff6665),
([w3,w4,w2,w1,w225,w0,w5,w6],dL 0x2903804718004b059,dS 0x56183b4d2b270f33252328172d3138030c021f01200537,dH 0x7b6e06ff777305ff6e0605ff0605ff6e0605ff01ff7a79756bff786e06ff777305ff0605ff76756904ff746e06ff736a0504ff69060504ff726b6a69ff71650301ff6e676503ff67650301ff67650301ff716c6b65ff716a6965ff70660201ff6f6e6601ff68660201ff6d660201ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w226,w0,w5,w6],dL 0x4e08903b01e01604d03e,dS 0xf3b1a83222712332328172d030c021f01200537,dH 0x767107ff770705ff710705ff770705ff710705ff01ff787707ff767107ff757405ff0705ff73690604ff72716904ff6a060504ff6a060504ff706b6a69ff6f6503ff676503ff676503ff67650301ff6f6c6b65ff6f6a6965ff6e660201ff6d660201ff68660201ff68660201ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w0,w5,w90],dL 0x18108218203b08901801e04d03e016,dS 0x1a1b0d0f0c2212331f0323022d01053728,dH 0x756e08ff74720a09ff736e0807ff726c6b0905ff716e0805ff706c6b0705ff6d6a0604ff6f6e6a0604ff6d6a0604ff6c6b6a060504ff666501ff666501ff666501ff666501ff666501ff68670302ff69670302ff68670302ff68670302ff68670302ff666501),
([w101,w3,w4,w2,w8,w1,w0,w5,w6],dL 0x13a17f04e115,dS 0x2b186d1c1a0d0c271f322e172d3122030212200105,dH 0x7675ff7903ff767503ff7803ff767503ff776b6aff0402ff767502ff74ff73ff7203ff6803ff7168ff7168ff7168ff7001ff6f03ff6b01ff6a01ff0201ff6801ff6e03ff6d03ff6665ff6665ff6665ff6665ff6601ff0301ff6cff6b01ff6a01ff0201ff6968ff67ff6665),
([w23,w3,w4,w2,w1,w0,w5,w6,w28],dL 0xcc14c183,dS 0x2b237902202d5a321a1c0d22031f28440501,dH 0x3ff6e02ff6e6dff6c02ff766bff6c6bff7502ff6f03ff6d03ff6b03ff0301ff0301ff0301ff0301ff747301ff72ff0302ff0302ff0302ff6867ff6801ff6602ff706f65ff7165ff6665ff6503ff0301ff0302ff030201ff706fff6e6dff6c6bff6aff69ff6867ff6665),
([w3,w4,w2,w8,w1,w0,w5,w6,w28],dL 0x7005185184082016138,dS 0xf18321c0d0c271220111a2b4428021f172d0105,dH 0x78ff6e01ff0403ff0701ff0403ff756e6dff060501ff7704ff0503ff0503ff0501ff760403ff756eff74ff73ff6901ff7269ff7169ff6a69ff6a69ff6a69ff70ff6f6b01ff6e6b01ff6d6b01ff6c6bff6b0201ff6a69ff6665ff6865ff6765ff6665ff6665ff6665ff6665ff6665),
([w3,w4,w2,w1,w91,w0,w5,w6],dL 0x16218604800600d047030002038025,dS 0x1a180c27121f232e2817321b2d312f0d0302012005,dH 0x796c0aff6e0a02ff6a0a02ff6e0a02ff6c0a0902ff04ff786e6908ff776c6908ff690802ff69080702ff766806ff756806ff680602ff68060502ff74736968ff716602ff726602ff6a660402ff66040201ff716602ff716602ff706f6e65ff6d6c6501ff6b6a02ff65030201ff69676501ff68676501ff67666501),
([w3,w4,w2,w1,w227,w0,w5,w6],dL 0x3b03e04d04a016,dS 0x3b0f12331a2254233224172d030c0102051f20,dH 0x766f02ff6f0502ff727105ff6f0502ff0502ff01ff776f02ff74736b6aff727105ff0502ff766f02ff75747366ff727105ff0502ff706a6866ff6f0201ff0201ff0201ff6e650201ff0201ff0201ff6d040302ff6c670403ff69670403ff67040302ff6b6a6967ff69686766ff650201),
([w59,w3,w4,w2,w8,w1,w0,w5,w6],dL 0x8204a115,dS 0x181c0d0c27129128172d32562203021f200105,dH 0x6c03ff6b03ff766c6bff776aff766a03ff6b03ff0302ff766cff75ff74ff7368ff7268ff6968ff6968ff6968ff717001ff6c01ff6b01ff6a01ff0201ff6901ff6f65ff6e65ff6665ff6665ff6665ff6665ff6601ff6dff6c01ff6b01ff6a01ff0201ff6968ff67ff6665),
([w228,w3,w4,w2,w1,w0,w5,w6],dL 0x2b18802803418700600404701e04901d,dS 0x705f181263282e172d1b1a1c0c032a0224200501,dH 0x6f6e6d07ff787708ff776d0807ff766b06ff6c6b06ff6c6b0806ff6a6905ff756905ff690805ff740605ff736f6704ff726d6704ff67080403ff6c6b06ff6a6905ff716508ff706508ff666508ff660806ff650805ff666508ff6f0b0a08ff6e6d090807ff01ff6c6b0601ff6a690503ff68670403ff66650201),
([w3,w4,w2,w1,w0,w5,w229,w6],dL 0xad18900400604701e04902801d,dS 0x2b0f1b1882932228172d92712f0d030c022a01200524,dH 0x902ff0802ff01ff7a79786dff0902ff6f0802ff776b06ff6c0602ff6c0602ff6c6b06ff6a6907ff69070402ff6f690402ff746d6a69ff766b6906ff73650504ff65050402ff756f02ff746d6765ff736c6b65ff736a6965ff72660301ff66030201ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w0,w5,w6,w230],dL 0x9218a00600404701e04902b01d,dS 0x1264952e222817946a2d311a2f0d030c022a01200524,dH 0x1ff0902ff0802ff0902ff720802ff706f6e6dff6b070201ff726b0201ff706f6c6bff766d6c6bff6a0602ff6a0602ff7a6906ff6a6906ff796b6906ff65050402ff787202ff77706f65ff766d6765ff756c6b65ff756a6965ff66030201ff74737266ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w9,w3,w4,w62,w2,w1,w0,w5,w6],dL 0x890b618b,dS 0x5203336a5f1f283f17360f1a2248022a24200501,dH 0x6e03ff75746eff787603ff756e6bff6b03ff776bff0301ff7601ff0301ff0301ff7501ff030201ff740201ff03ff73ff7267ff6703ff6867ff7167ff0301ff7101ff7065ff6503ff6665ff6665ff0301ff6f01ff6665ff6e03ff6dff6cff6b03ff6a6901ff030201ff6867ff6665),
([w10,w3,w4,w62,w2,w1,w0,w5,w6],dL 0x820e418c,dS 0x5c1b187170232e3f2d360f1a0d0c034624200501,dH 0x6d03ff787703ff75746dff766aff6b6aff6b6aff690301ff7501ff7401ff6903ff030201ff7501ff740201ff73ff03ff6703ff7267ff6867ff6703ff6701ff7101ff6503ff7065ff6665ff6503ff6501ff6f01ff6665ff6eff6d03ff6cff6b6aff690301ff030201ff6867ff6665),
([w42,w4,w2,w1,w0,w5,w6],dL 0x8219308902119205903e00506d0030b0001,dS 0x2b1b0e0f2322610d282e2420530c4606172d0501,dH 0x7776750b0a08ff7877710c0b09ff7673710a0908ff756b05ff746b05ff736b05ff6a6903ff726903ff716903ff690503ff706d0706ff6f6d0706ff6e6d0706ff6c6b0504ff6a690302ff686501ff676501ff666501ff666501ff666501ff666501),
([w231,w4,w2,w1,w0,w5,w6],dL 0x8219504b19404802f04d00509400306c002,dS 0xf2b1b0e181e2712282e0d22200323021f172d0501,dH 0x7977760b0a09ff78776e0c0b07ff766f6e0a0907ff756b05ff746b05ff6c6b05ff736903ff726903ff6a6903ff6a0503ff716d0806ff706d0806ff6f6e6d080706ff6c6b0504ff6a690302ff686501ff676501ff666501ff666501ff666501ff666501),
([w3,w43,w2,w1,w0,w5,w6],dL 0x8219b08903b19a04d03e005114003136016,dS 0x2b111c6e221a0d282e02172d0501480c471f2420,dH 0x76730a08ff7877720c0b09ff7673720a0908ff756905ff6a6905ff746905ff686703ff736703ff726703ff680503ff716501ff706501ff666501ff650501ff6f0301ff6e6b0706ff6d6b0706ff6c6b0706ff6a690504ff68670302ff666501),
([w232,w3,w2,w1,w0,w5,w6],dL 0x4c19d08903819c03f059005135003111030,dS 0x2b111a0d1c181e2712172d05010323021f2e282420,dH 0x77750a08ff7978760c0b09ff7776750a0908ff746b05ff736b05ff6c6b05ff726903ff716903ff6a6903ff6a0503ff706d0706ff6f6d0706ff6e6d0706ff6c6b0504ff6a690302ff676501ff686501ff666501ff676501ff676501ff666501),
([w3,w4,w7,w1,w13,w0,w5,w6],dL 0x711908901e04719000303400403f,dS 0x2f1b120f1c64282e6b172d0d02231f01200524,dH 0x767409ff767409ff77736c03ff766b0904ff756b04ff6b0a0403ff746a0905ff736a0805ff6a05ff02ff726902ff690802ff01ff03ff6a0502ff71650706ff70650706ff6c676506ff6b0704ff6a650605ff6f6902ff6e660301ff6d660301ff6c686601ff6b0403ff6a686601ff69660201ff68676665),
([w61,w3,w4,w1,w13,w0,w5,w6],dL 0x1a207c01e0471a108b0031a000403f,dS 0x1b1c2e170f1a2d0d1261240223636b2028011f05,dH 0x780a05ff78740aff777305ff786f0a04ff770504ff706f04ff0906ff6b0605ff0906ff02ff74696807ff76080705ff716e6807ff6f0804ff6b690706ff75746501ff73720501ff71676501ff706f04ff6b676501ff6e686765ff0502ff01ff660502ff6d0402ff6c6b660302ff6a696866ff67666501),
([w3,w4,w2,w8,w13,w0,w5,w6],dL 0x708207c03100604801d049199,dS 0x221b181c641a282e2b6b172d035d231f01200524,dH 0x757307ff78777006ff757307ff766c01ff756c0701ff6c090601ff6a0805ff730705ff04ff06ff746901ff73690701ff6901ff02ff690501ff72650604ff71650604ff70676504ff6c0601ff6a650504ff6f6901ff6e660302ff6d660302ff68660302ff6c030201ff6b6a6866ff69660201ff68676665),
([w60,w3,w4,w2,w13,w0,w5,w6],dL 0x1a211901d0490bd1a50061a4048,dS 0x1b1c0f281a0d6e172d1824031f6430205d052301,dH 0x770905ff787605ff777409ff6f0904ff776f0904ff726f04ff6b0504ff0804ff0804ff03ff76750501ff746a6901ff736e6901ff726f04ff6b6a0401ff71070605ff70650706ff67650706ff6f070604ff6b670604ff6e696701ff01ff0503ff660503ff6d0403ff6c6b6602ff6a696601ff68676665),
([w3,w4,w2,w1,w102,w0,w5,w6],dL 0x821a70891a619f11704801803f00e,dS 0xf1b1a1c181e27122e28172d0323021f01200524,dH 0x7877760aff78770a09ff76750807ff78770a09ff76750807ff01ff746b0603ff736b0603ff6c6b0603ff6c6b0603ff72690501ff71690501ff6a690501ff6a690501ff6c6b6a03ff6f650403ff70650403ff67650403ff67650403ff6f6c6b65ff6f6a6901ff6e660201ff6d660201ff68660201ff68660201ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w102,w5,w6],dL 0x821a70891a604801800519f11703f00e,dS 0xf1b1a1c181e2712282e24200323172d021f0105,dH 0x76750908ff78770b0aff76750908ff746b05ff736b05ff6c6b05ff72670301ff71670301ff68670301ff6c6b05ff706d0706ff6f6d0706ff6e6d0706ff6c6b0504ff68670301ff6a650201ff69650201ff66650201ff66650201ff6867666501ff66650201),
([w233,w3,w4,w2,w1,w5,w6],dL 0x890180481aa0051a91a803f00e007,dS 0x6e1c6128202e1a530c46172d471f01052b220d2f,dH 0x77720a07ff787006ff77700706ff6c6b0402ff766b0402ff706c0602ff75730908ff747372090807ff71700605ff6f6b0402ff6e690302ff6d690302ff6a690302ff6c6b6a6902ff6a690302ff686501ff666501ff676501ff676501ff676501ff666501),
([w234,w3,w4,w2,w1,w0,w5,w6],dL 0x1a200508b1a01ac01804800e03f028,dS 0x1b0f6424281e171205231f20012d,dH 0x801ff72710aff0801ff71690a090704ff0801ff6d690704ff706808ff680801ff6b6808ff6b6808ff6e670504ff0801ff6f670504ff6e6d6967ff6b6808ff6c650302ff0801ff6a650302ff6a696502ff6b6808ff6a67650503ff0801ff02ff0801ff69070401ff68060201ff67050401ff6665030201),
([w235,w3,w4,w2,w1,w0,w5,w6],dL 0x1a20030bd1ae1a401804800e03f02b,dS 0x1c1a2e24182d27231f200117,dH 0x801ff0801ff706f0aff0a0801ff700a08ff6c6908ff0801ff6f680a090602ff6a680602ff6c6908ff0801ff6e670504ff6d670504ff6c6908ff6a680602ff0801ff6b650302ff66650302ff69660802ff6a686665ff67666503ff02ff0801ff0801ff69070401ff68060201ff67050401ff6665030201),
([w3,w4,w2,w1,w236,w0,w5,w6],dL 0x3101601e03004700b112,dS 0x1c1b1a0f2b6922182712282e172d030c021f01200524,dH 0x7a797877ff767407ff757407ff0701ff0701ff03ff736b01ff6c6b01ff6c6b01ff6c6b01ff726901ff716901ff6a6901ff6a6901ff6a6901ff70650503ff6f650503ff67650503ff0605040301ff6c6b01ff6a6901ff6e6602ff6d6602ff686602ff660201ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w0,w5,w237,w6],dL 0x1b011b1af00500404701e04b,dS 0x1b0f186482572228172d4c332f0d030c121f01200524,dH 0x80701ff0601ff02ff7a7907ff0701ff6f0601ff786b05ff6c0501ff6f0501ff746d6c6bff776904ff69040201ff6f690201ff746d6a69ff766b6a69ff73650302ff73030201ff756f01ff746d6765ff736c6b65ff736a6965ff726601ff686601ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w0,w5,w6,w238],dL 0x11202b092,dS 0x1b2e2228174f0f2d311a2f0d030c271f01200524,dH 0x7801ff0201ff0201ff0201ff0201ff706f6e6dff0201ff0201ff6c6b03ff6c6b03ff690201ff690201ff0301ff6a6901ff6a6901ff0201ff0201ff77706f65ff766d6765ff756c6b65ff6a6901ff0201ff74737266ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w35,w34,w3,w4,w1,w0,w5,w6],dL 0x3100b11200e003004,dS 0x1c1b1a0f2b5f2218282e242003172d0c1f6b0501022a,dH 0x7a797877ff767406ff757406ff736b04ff6e6b04ff6e0604ff726f06ff716f06ff706f06ff6e0604ff6d6705ff6c6705ff670605ff680504ff670605ff0602ff0602ff01ff6b690402ff6a6902ff680502ff0401ff0401ff0401ff02ff660401ff67660301ff650201),
([w35,w3,w4,w1,w0,w5,w22,w6],dL 0x1b51af03100b112004,dS 0x642b18320f6b2e5722171f2d4c332f0d0c032402232812016105,dH 0x7e7402ff7b7a710605ff01ff7d7b7a6fff700402ff71706f04ff7c6d02ff6e6d02ff6e6d02ff6e6d02ff7b7a6c69ff797402ff78777169ff766f6c69ff6e6d02ff756503ff74650302ff73727165ff706f6765ff6e6d02ff6c696765ff0201ff6b02ff0201ff0201ff6a02ff69660201ff68676665),
([w9,w35,w3,w4,w2,w1,w0,w5,w6],dL 0x7c18b,dS 0xd3b0c791f282e172d3323020f1b1a034824200501,dH 0x6c02ff6d6cff7902ff7802ff7769ff6a6902ff0201ff7001ff0201ff767501ff7467ff7302ff6867ff6a6902ff0201ff7265ff7102ff6665ff6602ff0201ff6665ff0201ff7001ff0201ff6fff6eff0201ff0201ff6d6cff6bff02ff6a6902ff0201ff6867ff6665ff0201),
([w3,w4,w2,w239,w1,w0,w5,w6],dL 0x3400100206603f00e,dS 0x682f12032328320f2e311a540d172d022a01200524,dH 0x7372706fff796d06ff786d06ff0603ff0603ff76750603ff0603ff0603ff01ff767503ff6a6903ff776903ff6a0603ff76750603ff6a0603ff74737265ff71706f65ff6e6d06ff0603ff0603ff6a6903ff6c660201ff6b660201ff68660201ff68030201ff660504030201ff6a696866ff68676665),
([w3,w4,w2,w1,w0,w5,w240,w6],dL 0x6600608b03f02800e,dS 0x2b320f562228172d4d1a2f0d1e0c022a01200524,dH 0x402ff0402ff01ff7877766dff0402ff0402ff0605ff0402ff0402ff6c6b05ff6a6904ff690402ff690402ff6a6904ff6b690504ff77767365ff0402ff756f02ff746d6765ff736c6b65ff736a6901ff72660301ff68030201ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w0,w5,w6,w241],dL 0x1b90b31b80061b704c03f02b00e,dS 0x8212645a2e222817663b2d311a2f0d1823022a01200524,dH 0x1ff090802ff0702ff0802ff720702ff706f6e6dff6b0602ff6b0602ff7b706f6bff766d6c6bff6a050201ff726a0201ff7a6f6901ff766d6a69ff796c6b69ff650402ff787202ff77706f65ff766d6765ff756c6b65ff756a6901ff68030201ff74737266ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w32,w23,w3,w4,w2,w0,w5,w6],dL 0x1803409e005,dS 0x1a0f68252712322e315402172d01181e0d28030522235d0c,dH 0x7c7b7674ff7a6c03ff796c03ff787202ff777202ff6c0302ff76756b04ff75746b04ff736c03ff726b0402ff716903ff706903ff6f6c6903ff690302ff6f6903ff6e6a02ff6d6a02ff6c0302ff01ff6b6a0402ff690302ff0301ff0301ff6803ff0301ff0301ff676601ff650201),
([w23,w3,w4,w2,w0,w5,w6,w21],dL 0x1bc0340cc0660a0,dS 0x822b2702285a2e225d2317663b2d311a2f0d200524031f1801,dH 0x4ff7d7402ff716f6e05ff760402ff7c716c04ff6f6e6d6cff7b7a0201ff0201ff0201ff0201ff74690302ff79787169ff776f6e69ff766c6b69ff0201ff757402ff73727165ff706f6e65ff6d6c6a65ff0201ff6b6a6965ff6802ff0201ff0201ff0201ff6701ff0201ff66650201),
([w10,w23,w3,w4,w2,w1,w0,w5,w6],dL 0x1be1191bd,dS 0x2b79282e172d3b031f0f1a1c24200501,dH 0x6902ff7402ff6a69ff6e03ff0302ff0302ff6e01ff0201ff0201ff730301ff7202ff7167ff6867ff0302ff0201ff7002ff6f65ff6665ff0302ff0201ff6665ff6e01ff0201ff0201ff6dff6cff0201ff0201ff6bff6a69ff02ff0302ff0201ff6867ff6665ff0201),
([w4,w2,w72,w1,w0,w5,w6],dL 0x1c004b1bf06600c04904704d002004,dS 0x491b1a1c180c0d03172d12232e24282001050602,dH 0x76750908ff7877720a06ff767572090806ff746d0705ff736d0705ff72716d070605ff706702ff6f6702ff686702ff686702ff666501ff6e6501ff666501ff6d6501ff680201ff6a690403ff6c690403ff6b690403ff6a690403ff686702ff666501),
([w70,w4,w2,w1,w0,w5,w6],dL 0x1c30251c21c106608e01d05903e004001,dS 0x2b1b1a1c180c0d0327122e2428201f02172d0501,dH 0x7776750b08ff7877720a0906ff7675720806ff74710705ff73710705ff737271070605ff706902ff6f6902ff6a6902ff6a6902ff6c6b0403ff6e6b0403ff6d6b0403ff6c6b0403ff6a6902ff686501ff676501ff666501ff666501ff666501ff666501),
([w3,w4,w2,w1,w0,w5,w12,w6],dL 0xf61c506607c04701e08900404b0280f3,dS 0x680f1b18695428172f0d030c026101200524,dH 0xb0a02ff0201ff04ff7675746dff0201ff0201ff736b0908ff6c090802ff0201ff726d6c6bff0504ff0201ff0201ff0504ff0504ff70650706ff67070602ff0201ff716d6765ff706c6b65ff690504ff6f6603ff660302ff0201ff6e6d6866ff6c6b6866ff6a696866ff68676665)]
set_option maxHeartbeats 0 in
noncomputable def ptopD8p4 : List StD := [
([w3,w4,w2,w1,w0,w12,w6],dL 0x1190871c51c706600404704b01e,dS 0x681b2f18036027022328170f2d311a0d0c61050124,dH 0x6c6b080702ff79786a0706ff776c6a0602ff766e69090705ff756c690502ff7574690605ff736804ff726804ff726804ff716804ff70650301ff70650301ff70650301ff7065050301ff686504ff6f6e66080702ff6d6c6b6602ff6a67660602ff6967660502ff6866040201ff676665030201),
([w3,w4,w2,w1,w0,w5,w6,w242],dL 0x2b092,dS 0x1b2b12642e5428174f0f2d311a2f0d030c022a01200524,dH 0x7b01ff0201ff0201ff0201ff0201ff706f6e6dff0201ff0201ff706f6c6bff7a6d6c6bff6a0201ff6a0201ff796901ff6a6901ff786901ff0201ff0201ff77706f65ff766d6765ff756c6b65ff6a6901ff0201ff74737266ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w3,w4,w7,w2,w8,w1,w0,w5,w6],dL 0x11907c0050030cc00d00b014,dS 0x1b1c1a0f2824200105,dH 0x6d07ff6d0801ff6c0701ff0401ff0401ff0403ff0801ff6b01ff04ff03ff0302ff0302ff0201ff0301ff050301ff6a03ff0703ff02ff0601ff050301ff01ff0403ff0403ff670401ff6901ff040301ff6902ff6867ff0201ff0201ff666502ff6665ff6665ff6665ff650201ff6665),
([w3,w4,w7,w2,w8,w1,w5,w6],dL 0x311206619f090117,dS 0x680c696d1f280f2e1a5417322d31032f0d02492201200524,dH 0x7674716fff0403ff0403ff7c6c03ff6d6c03ff7b03ff0501ff0501ff0301ff060301ff6a6901ff7a6901ff790301ff060301ff7801ff77767165ff75746f65ff0403ff736c03ff6b0501ff6a6901ff72716602ff706f6602ff6e0403ff6d6c6866ff6b680201ff6a696601ff68676665),
([w103,w3,w4,w7,w2,w1,w5,w6],dL 0x3b0900031a819f,dS 0x1a0f6e271269232e5317322d310c4802224905246803255428202f350d01,dH 0x82817876ff807401ff757401ff7f7302ff7e7302ff7c0201ff727102ff7d7102ff7c0201ff05ff786a6905ff7b766905ff7a7401ff73690502ff727102ff79786504ff77766504ff757401ff73650402ff727102ff706f6965ff6e6601ff686601ff6d01ff030201ff6c0201ff6b6a6966ff68676665),
([w45,w3,w4,w7,w2,w1,w0,w5,w6],dL 0x8900b0140f600319f11b1ac,dS 0x3b0f2e241a2f0328200501,dH 0x6e08ff6f0605ff0805ff6f03ff0805ff6a03ff0701ff0701ff0706ff0801ff6e01ff080201ff07ff030201ff06ff6805ff6d05ff6706ff6803ff0701ff6c01ff070605ff070605ff6a07ff6603ff6501ff070601ff6665ff0503ff6bff6a03ff69ff0401ff030201ff6867ff6665),
([w9,w3,w4,w7,w2,w1,w0,w5,w6],dL 0x4b0b61cb0f318b,dS 0xd18330f23282e0c172d1b1a030224200501,dH 0x6c02ff6c04ff7602ff756aff6f02ff6a04ff7301ff7401ff6904ff7201ff7301ff050201ff03ff7201ff04ff7167ff7002ff6704ff6f6a67ff6701ff6801ff6e65ff6d02ff6504ff6665ff6501ff0501ff6665ff6c04ff6bff02ff6a04ff690401ff030201ff6867ff6665),
([w10,w3,w4,w7,w2,w1,w0,w5,w6],dL 0x2b0f60250e41bd1c418c,dS 0x6818593323280c17310f1c030224200501,dH 0x6b02ff7502ff6b0604ff7402ff6f06ff6a04ff7301ff7201ff6904ff7101ff070201ff0601ff03ff7101ff04ff7002ff6d6b67ff6704ff6f6a67ff6701ff6801ff6e02ff6d05ff6504ff6a05ff6501ff0501ff6665ff6cff6b04ff02ff6a04ff690401ff030201ff6867ff6665),
([w3,w4,w2,w1,w0,w104,w5,w6,w21],dL 0x1d01cf1ce0a0,dS 0xf6a2b0d033b131c1a6e18252a6102227d2e242820461f172d350105,dH 0x80ff040302ff7978ff0201ff7f7bff7978ff7571ff7e71ff797871ff7dff7cff7b7a76ff797876ff7776ff7571ff6b6aff746aff736aff72ff71706aff6b6aff6d6cff6d6cff6f6cff6d6cff6e6cff6d6cff6b6aff6665ff6965ff6865ff6765ff6665ff6665ff6665ff6665),
([w243,w3,w4,w2,w1,w0,w5,w6],dL 0x8b18b03b03800e03f028,dS 0x2b183b0f032a24220d281712051f20012d,dH 0x701ff7573726dff0701ff74737271ff0701ff716e6d04ff706807ff680701ff6a6807ff6a6807ff6c670504ff0701ff6f6e6d67ff6c670504ff6a6807ff6b650302ff0701ff69650302ff69650302ff6a6807ff6967650503ff0701ff02ff0701ff0701ff68060201ff67050401ff6665030201),
([w244,w3,w4,w2,w1,w0,w5,w6],dL 0x1d108900708218c03b03800e03f02b,dS 0x1c612c250e271a220c1f200117,dH 0x6b0a0901ff6a0801ff716a0908ff690701ff710a0907ff6a0807ff68060201ff706b6802ff6c080602ff6c690702ff67050401ff6f6b670904ff6e6a08ff69670704ff6c680602ff66030201ff6d6b650902ff6a660802ff69660702ff6c686509ff67666503ff02ff6b0a0901ff6a080401ff690701ff68060201ff67050401ff6665030201),
([w3,w4,w2,w245,w0,w5,w6],dL 0x1d308201e0471d200700400502f021,dS 0xf1b68182a612528202e1a541f46172d2f0d030c0105,dH 0x7a79700a0906ff786905ff6a6905ff776703ff686703ff680503ff766d04ff756d04ff740504ff6d0403ff73710807ff727170080706ff6f6905ff686703ff6e6d04ff6c650201ff6b650201ff6a69666501ff6867030201ff66650201ff66650201),
([w3,w4,w2,w246,w0,w5,w6],dL 0x1d501e0471d400700600404901d,dS 0x1c1b2b18271228202e1a220d1f02172d030c0105,dH 0x78776f0906ff766d05ff6e6d05ff756704ff686704ff680504ff746b03ff736b03ff6b0503ff6c0403ff72700807ff71706f080706ff6e6d05ff68670401ff6c6b03ff6a650201ff69650201ff66650201ff6867666501ff66650201ff66650201),
([w3,w4,w2,w1,w0,w5,w247,w6],dL 0xb600404701e02f028021,dS 0x68183b0f71692a5f23575428172d4c332f0d030c121f01200524,dH 0x702ff0702ff01ff7e6d07ff6e0702ff6e0702ff7d7c7b6bff0702ff7a6f02ff796d6c01ff786906ff69060402ff6f690402ff776d6a01ff766b6a69ff73650504ff65050402ff756f02ff746d6701ff736c6b65ff736a6965ff72660301ff66030201ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w0,w5,w6,w248],dL 0x9200404701e02f02b021,dS 0x61332b232e54281794592d311a2f0d030c271f01200524,dH 0x1ff0702ff0702ff0702ff0702ff706f6e6dff0702ff737202ff706f6c6bff796d6c01ff69060402ff72690402ff7b7a6f69ff796d6a01ff786b6a69ff65050402ff737202ff77706f65ff766d6701ff756c6b65ff756a6965ff66030201ff74737266ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w105,w3,w4,w2,w8,w1,w5,w6],dL 0x1580210051a9117,dS 0x1a0f181e68612e28544617322d31030d2f1f47692502202449012205,dH 0x807f7573ff7e7202ff7d7202ff7c7002ff717002ff04ff6f6e01ff7b6e01ff6f0201ff6f0201ff79756905ff7a736905ff79720502ff787002ff776e01ff76756504ff74736504ff72650402ff717002ff6f6e01ff6a696765ff686601ff6d6601ff030201ff6c0201ff6b01ff6a696866ff68676665),
([w3,w249,w2,w1,w0,w5,w6],dL 0x4c1da0891d904801911203f059003113030,dS 0xf2b1b541c180c25032712622e281f172d050102462024,dH 0x7b79770b0a09ff7a79740c0b07ff7877740a0907ff76730806ff75730806ff757473080706ff726703ff716703ff686703ff706703ff6e6501ff6f6501ff666501ff6e6501ff6d0301ff6c690504ff6b690504ff6a690504ff6a690504ff68670302ff666501),
([w3,w93,w2,w1,w0,w5,w6],dL 0x1dc0891db01810a11204d03e003137016,dS 0x2b1b1a1c180c0d0327122e28172d0501021f2420,dH 0x76750a09ff7877720b07ff7675720a0907ff74710806ff73710806ff737271080706ff706703ff6f6703ff686703ff686703ff6d6501ff6e6501ff666501ff6d6501ff680301ff6c690504ff6b690504ff6a690504ff6a690504ff68670302ff666501),
([w3,w4,w2,w1,w0,w5,w250,w6],dL 0x8b11200303103f02800e,dS 0x183b28172d4e1a490d030c026101200524,dH 0x702ff0702ff01ff6e6d04ff070402ff070402ff75746b06ff6c070602ff706f02ff6e6d04ff0504ff6a0402ff0504ff6a6904ff0504ff736504ff650402ff650402ff676504ff736504ff736504ff72660301ff68030201ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w0,w5,w6,w251],dL 0x1e11e00821121df1de04c03f02b00e,dS 0x5f1268648c2e2817735b2d311a4922030c022a01200524,dH 0x1ff0a0902ff0602ff0602ff0602ff7b706f6dff6c080702ff720602ff706f6c6bff796d6c6bff6a050201ff726a0201ff7a6f6901ff796d6a69ff786b6901ff650402ff777202ff76706f65ff6e6d6765ff756c6b65ff756a6901ff68030201ff74737266ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w32,w34,w3,w4,w2,w1,w0,w5,w6],dL 0xcc04800b03f1e203409e,dS 0x32832315b051b1a0c022001,dH 0x6d69ff6a02ff6d02ff0702ff0702ff0705ff0701ff0701ff0701ff700201ff6c07ff6d07ff660702ff6f02ff6f01ff6e02ff6d02ff6b6505ff6507ff6702ff6602ff6c01ff6901ff03ff060201ff02ff070601ff6b01ff6a02ff6902ff05ff68ff6702ff6602ff650504ff030201),
([w34,w3,w4,w2,w1,w0,w5,w6,w21],dL 0x1d01e10310a01df02b0cc048,dS 0xf2b312228172d3b1a1c6e181f200501,dH 0x74ff080702ff6b04ff7102ff7304ff6c6bff04ff6904ff6b6902ff6a69ff0605ff0502ff0502ff0502ff6905ff706706ff700402ff7202ff7102ff7067ff7005ff6502ff6f04ff6e65ff6665ff6502ff0502ff6502ff060501ff6d0403ff6c6bff02ff6a6901ff68ff670201ff6665),
([w10,w34,w3,w4,w2,w1,w0,w5,w6],dL 0x4c0e418c1df1bd,dS 0x2b181b2e28172d1a0c0f1c030224200501,dH 0x6b02ff7502ff6b04ff7402ff6d6aff6a04ff730201ff6b6901ff6904ff6a6901ff7102ff7267ff6704ff7167ff7101ff7002ff6f65ff6504ff6665ff6601ff6665ff050201ff6e01ff03ff6d01ff04ff0501ff6601ff6cff6b04ff02ff6a04ff690401ff6867ff6665ff030201),
([w3,w4,w2,w1,w0,w106,w5,w22,w6],dL 0x1e51e41031e3,dS 0x1a712f226e48036d1b0f0233746112250d230c2e242028172d0105,dH 0x40301ff7776ff7fff7702ff0201ff7e74ff77766fff7d6fff706fff7cff7b6dff7a6dff6e6dff79ff786f6dff777671ff75ff747371ff7271ff706fff6e6dff6a69ff6a69ff6c69ff6a69ff6b69ff6a69ff6a69ff6865ff6665ff6765ff6665ff6665ff6665ff6665ff6665),
([w32,w3,w4,w2,w1,w0,w5,w22,w6],dL 0x1e51e70341031e602800b03f,dS 0x1a0d2e2832054c2f0f330c6112242001,dH 0x80702ff7004ff74ff706d6cff6d02ff7304ff0502ff0605ff0502ff0502ff706802ff04ff6804ff6968ff6805ff7166ff7102ff7204ff6766ff0502ff7102ff7002ff6f6506ff6e02ff6d02ff6505ff6968ff6602ff6c05ff060501ff6b0403ff02ff6aff696801ff6766ff650201),
([w3,w4,w2,w1,w0,w22,w107,w6],dL 0x40ef0310b2196,dS 0x228e183b71609902235756542817320f4c334e1a4a0d030c126101200524,dH 0x710403ff700402ff050302ff746d0403ff8203ff810302ff807f736bff7e7103ff706f02ff7d6d03ff0302ff7c690302ff7b02ff6d0302ff7a6b690302ff76747365ff79716765ff78766f65ff776d6765ff766c6b65ff76696501ff75747366ff72716866ff706f6866ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w39,w0,w5,w6],dL 0xf61e80040f300511200300d02300100203f00e,dS 0x8e0f183b4d272e1c2f28172d030c026101200524,dH 0x750d0aff77750dff78710a06ff77750d0cff710b0a05ff01ff76756b08ff74716c6bff706c6b08ff6c6b0908ff736907ff6a6907ff6a6907ff6a0705ff6b690701ff6f650605ff72716506ff706765ff67650605ff6f6c6b65ff6f696505ff6e660201ff6d660201ff68660201ff6604030201ff6c6b6866ff6a696866ff68676665),
([w94,w3,w4,w2,w1,w0,w5],dL 0x1a1121e91810821b104c00e03f02b,dS 0x1c4e642e24032d2a3b0c12322005010f,dH 0x747308ff6b090806ff6f6b0906ff6a080502ff6d6a0502ff726a060502ff710a0804ff70680a04ff6f6b090604ff6d6a0502ff6e080302ff67660302ff67660302ff6d6a676602ff67660302ff6965080701ff69650701ff6c6b650601ff6a6965050201ff6968650401ff676665030201),
([w3,w4,w2,w1,w252,w0,w5,w6],dL 0x3104b08b,dS 0x2b183b253728170f1a3122030c026101200524,dH 0x6f6e01ff776d03ff6e0301ff0301ff6e0301ff02ff7675706bff6f6e01ff746d03ff0301ff0301ff6a690301ff6a690301ff6a6901ff0301ff726503ff6e0301ff676503ff730301ff726503ff720301ff71706602ff6f6e01ff6d680302ff66030201ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w253,w0,w5,w6],dL 0x1ea08911208201a04c09203f00e,dS 0x1c0f4e3b231264322e282d17030c022a01200524,dH 0x777103ff777103ff78760908ff777103ff76090803ff01ff757103ff6c6b0706ff6c6b0706ff74070603ff6a6903ff736903ff6a6903ff6a6903ff726903ff716f0503ff70650504ff67650504ff65050403ff6f6c6b65ff6f6a6901ff6d660201ff6e660201ff68660201ff6d660201ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w254,w0,w5,w6],dL 0x160300b3031025,dS 0xd3b33281b321a315e22030c022a01200524,dH 0x706f03ff710302ff6f0302ff710302ff6f0302ff7602ff757103ff706f03ff6e6d02ff0302ff6a690302ff740302ff6a6902ff6a690201ff0302ff710302ff6f0302ff676502ff05040302ff736502ff6a6902ff727103ff706f0301ff6e6d02ff68030201ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w0,w52,w6],dL 0xf81eb03106600404704b01e,dS 0x2b1803226428121b17311a0d0c2a050124,dH 0x6e6c07ff756e0706ff6c6b0802ff746e0705ff6c6b0802ff7372690605ff680704ff680704ff6f6804ff716804ff70070301ff70650301ff70650301ff7065050301ff6f6804ff6e6d0702ff6c6b676602ff6a67660602ff6967660502ff6866040201ff676665030201),
([w44,w3,w4,w2,w8,w1,w0,w5,w6],dL 0x820cc00d17f1ae0050b3117,dS 0x1a3364172d0f220220280105,dH 0x7008ff0805ff6f0605ff0704ff0704ff0706ff0802ff700402ff07ff06ff6e05ff6f01ff6a01ff6e0401ff0201ff6705ff070605ff6a07ff6704ff070604ff6801ff6d05ff6c05ff6665ff6504ff6504ff6601ff6665ff6bff0501ff6a01ff040301ff0201ff69ff6867ff6665),
([w3,w2,w1,w73,w0,w5,w6],dL 0x4c1ee1ed11201b047006030049059,dS 0xf2b1b1c2e181e5427122202281f172d2024030105,dH 0x79770a0908ff78776f0a0906ff76726f0806ff6d6803ff756803ff696803ff746704ff736704ff72670604ff6d0403ff716c0705ff706c0705ff6f6e6c070605ff6d6803ff6c670402ff6b650201ff6a650201ff66650201ff6968030201ff6766650201ff66650201),
([w71,w3,w2,w1,w0,w5,w6],dL 0x1f11f00231ef11215601e00604d03e016,dS 0xf2b1b1c180c27120d22020323172d01052e282420,dH 0x7977760b0a08ff7877700a06ff767170090806ff756d04ff746d04ff6e6d04ff736f0705ff726f0705ff71706f070605ff6e6d04ff6c690302ff6b690302ff6a690302ff6a690302ff6a690302ff676501ff686501ff666501ff676501ff676501ff666501),
([w3,w4,w2,w1,w0,w5,w255,w6],dL 0xad04901d1f2028,dS 0x182782320f2228171a490d030c021f01200524,dH 0x501ff0201ff03ff74736e6dff0201ff0201ff776b05ff0201ff0201ff6c6b05ff76747369ff0501ff0201ff6e6d6a69ff756b05ff74737165ff0501ff0201ff726d6765ff716c6b65ff716a6965ff70660403ff68040301ff6f660201ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w0,w5,w6,w11],dL 0x17f1f311211904c04901d184082006,dS 0x691233682e282d311a492203021f01200524,dH 0x1ff0a0902ff0302ff0302ff0302ff766f6e6cff0301ff060301ff0201ff0201ff6a080702ff0302ff75746e69ff736c6a69ff0201ff650602ff0302ff726f6e65ff6d6c6765ff0201ff716a6965ff68050402ff0302ff706f6e66ff6d6c6866ff6b0201ff6a696866ff68676665),
([w3,w4,w2,w1,w0,w5,w11],dL 0x7c13a1f31f511204c00604901d,dS 0x691c1e120268320f2e15242b6e20281f2d030105,dH 0x7271080704ff78726d0604ff78776d0706ff6c6703ff766703ff6c6703ff7472690504ff756f69090705ff7473690605ff696703ff72716b6a04ff706f6a080704ff6e6d6a0604ff6c6703ff6b6a690504ff66650201ff68650201ff66650201ff67650301ff66650201ff66650201),
([w9,w3,w4,w2,w8,w1,w0,w5,w6],dL 0x17f0280230b61f91f21f8,dS 0x693b4d2712322e172d1b1a031f0224200501,dH 0x6d02ff6d0704ff7602ff7501ff7401ff6b04ff0701ff060201ff03ff04ff7369ff7202ff6904ff6a01ff6a01ff7105ff7002ff6704ff6b0501ff0501ff6a69ff6f65ff6e02ff6504ff6601ff6601ff6665ff6665ff6d04ff6cff02ff6b0401ff030201ff6a69ff6867ff6665),
([w10,w3,w4,w2,w8,w1,w0,w5,w6],dL 0x4c0e41fa1841be,dS 0x2b3b1a27122e28172d0f1c031f0224200501,dH 0x6c02ff7602ff6c04ff7501ff7401ff6b04ff050201ff7401ff03ff04ff7302ff7269ff6904ff6a01ff6a01ff7002ff7167ff6704ff706b01ff0501ff6a69ff6f02ff6e65ff6504ff6601ff6601ff6665ff6665ff6dff6c04ff02ff6b0401ff030201ff6a69ff6867ff6665),
([w256,w3,w4,w2,w1,w0,w5,w6],dL 0x1fd0820071f808901804802102f028,dS 0x6e1b11201e02172f0f25231f240501,dH 0x6b0a0901ff726a0908ff6a0801ff736b6904ff69070401ff6f080704ff72680906ff680601ff6c0806ff6e6806ff716b670904ff67050401ff706a0804ff6f696709ff6e680604ff6d6b650902ff65030201ff6c6a08ff69666502ff68660602ff67666502ff6b0a0901ff02ff6a080201ff69070401ff680601ff67050401ff6665030201),
([w257,w3,w4,w2,w1,w0,w5,w6],dL 0xbd01804802102f02b,dS 0x12331a2502232e18282d2f0d0c240501,dH 0x601ff0601ff73726a69ff680601ff6d6806ff6d6806ff0601ff74737270ff71706902ff6f6806ff0601ff6e670504ff6c696704ff6d6806ff6c670504ff0601ff6b650302ff6a696665ff68650602ff66650302ff67666502ff02ff0601ff0601ff680601ff0601ff67050401ff6665030201),
([w3,w4,w258,w1,w0,w5,w6],dL 0x8903b0381fe00700600303f00e,dS 0x1c2b5f6e271228202e1a22250c53172d021f0105,dH 0x786f0906ff776d05ff766d05ff756b04ff6f6b0604ff6d0504ff746703ff736703ff680503ff670403ff72700807ff71706f080706ff6e6d05ff6c6b04ff686703ff6a650201ff69650201ff66650201ff66650201ff6867666501ff66650201),
([w3,w4,w259,w1,w0,w5,w6],dL 0x20001e0471ff00700600404901d,dS 0x1c1b2b18271228202e1a220d1f02172d030c0105,dH 0x78776f0906ff766d05ff6e6d05ff756704ff686704ff680504ff746b03ff736b03ff6b0503ff6c0403ff72700807ff71706f080706ff6e6d05ff68670401ff6c6b03ff6a650201ff69650201ff66650201ff6867666501ff66650201ff66650201),
([w3,w4,w2,w1,w0,w5,w260,w6],dL 0xad20220100700608903803b04902801d,dS 0xf6e2723932228172d4d71490d1e0c021f01200524,dH 0x790b0a02ff0902ff01ff6e6d08ff6e0802ff6f6e0402ff786b07ff76070201ff766f0201ff6e6d6c04ff776906ff690602ff706f02ff6e6d6a04ff766b6a69ff73650504ff65050402ff756f02ff746d6765ff736c6b65ff736a6965ff72660301ff66030201ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w0,w5,w6,w261],dL 0xe403803b04902b01d,dS 0x696a123368235a2e2817663b2d311a4922180c021f01200524,dH 0x1ff0602ff0602ff6d0602ff6d0602ff7d6d06ff0602ff0602ff706f6c6bff796d06ff0602ff7c7202ff7b7a6f69ff796d6a04ff786b6a69ff65050402ff777202ff76706f65ff6e6d6765ff756c6b65ff756a6965ff66030201ff74737266ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w262,w4,w2,w1,w0,w5,w6],dL 0x8220604b00f2050660b104803f04d002,dS 0x491b1a0d1c181e125d2e240320060228172d0105,dH 0x76740907ff7877750b0a08ff767574090807ff736d0504ff726d0504ff706d0504ff6b6a0603ff716a0603ff6b6a0603ff706d050403ff6c690402ff6f690402ff6e690402ff6d6c690402ff6b6a69040302ff686501ff676501ff666501ff666501ff666501ff666501),
([w96,w4,w2,w1,w0,w5,w6],dL 0x8220920800e0a706600520705903e001,dS 0xf2b1b0d1c180c1206220223032e242028172d0501,dH 0x79770b0a09ff7877700b0a07ff7675700907ff746d05ff736d05ff6e6d05ff716f0806ff726f0806ff71706f080706ff6e6d0504ff6a690302ff6c690302ff6b690302ff6a690302ff6a690302ff686501ff676501ff666501ff666501ff666501ff666501),
([w3,w4,w2,w1,w0,w5,w263,w6],dL 0x1e720a0890661e604801804b,dS 0x681b180f69272582725428172d4e9b2f0d030c021f01200524,dH 0x80701ff0401ff02ff7d7c7a6dff0401ff0401ff7b7a6b02ff0401ff0401ff796d6c6bff786906ff69060501ff6f0401ff776d6a69ff766b6a02ff73650302ff67030201ff756f01ff746d6765ff736c6b65ff736a6965ff726601ff716601ff71706f66ff6e6d6866ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w0,w5,w6,w264],dL 0xbd066005048018034,dS 0x2b271233255b0f2e311a540d6e0328172d021f01200524,dH 0x2ff0601ff767506ff7b0601ff7b0601ff777001ff6f6e01ff0401ff0401ff6f6e01ff69060501ff7a767569ff79787269ff777001ff0401ff67030201ff76756d65ff74737265ff717001ff6f6e01ff6d6a6965ff6c6601ff6c6601ff6b6601ff686601ff686601ff6a696866ff68676665),
([w9,w32,w3,w4,w2,w1,w0,w5,w6],dL 0x4b0b61f81e61f9,dS 0xd1c12282e172d0f2a1b1a031f0224200501,dH 0x6d02ff6d04ff7602ff6d6b01ff750201ff6b04ff6e69ff7402ff6904ff6901ff7367ff7202ff6704ff6701ff6a69ff7165ff7002ff6504ff6501ff6665ff6665ff6f01ff050201ff03ff04ff6e01ff6801ff0501ff6d04ff6cff02ff6b0401ff6a69ff6867ff6665ff030201),
([w3,w4,w2,w1,w265,w0,w5,w6],dL 0x20d08206608904801004b0ad,dS 0x1b5b182733823728171a31030c021f01200524,dH 0x6e6d01ff77760807ff6e6d01ff76080701ff6e6d01ff02ff756b01ff6c6b01ff6c6b01ff6c6b01ff74690605ff736d01ff6a690605ff69060501ff726b01ff70650403ff6e6d01ff67650403ff71040301ff6c6b01ff706a6965ff6f660302ff6e6d0301ff68660302ff66030201ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w266,w0,w5,w6],dL 0x11b02300100203404901d,dS 0x3b0f332f321c31832528172d030c021f01200524,dH 0x777407ff740703ff720703ff740703ff720703ff01ff780703ff6c6b0703ff6c6b03ff6c6b0603ff777407ff767207ff757003ff0703ff0703ff746f0706ff737207ff717003ff67070603ff6c6b03ff6f6a6965ff6e6603ff6d6603ff686603ff660504030201ff6c6b6866ff6a696866ff68676665),
([w3,w4,w2,w1,w0,w5,w55],dL 0x18120e03400611204c04901d,dS 0x120282320f1c2e240d20281f2d130c0105,dH 0x727007ff72710803ff706d0706ff670705ff670705ff686705ff72710803ff75700704ff746d6a0604ff736705ff72716c6b03ff706f0703ff6e6d6b0603ff6b67050301ff6c6b6a0403ff66650201ff69650201ff66650201ff6867666501ff66650201ff66650201),
([w3,w4,w2,w1,w0,w5,w21,w108],dL 0x60ef034118191,dS 0x7b13036a1233685a5b2e15556e28663b4f2d31492b18021f01200524,dH 0x50302ff710403ff780402ff04ff800302ff6e6c0403ff7f6b0302ff7e02ff0302ff6c0302ff7d7103ff787002ff7c7b6e69ff7a6c03ff6b6a0302ff79716701ff78737065ff77766e65ff756c6701ff74736b65ff736a6965ff72716866ff70686601ff6f6e6601ff6d6c6866ff6b686601ff6a696866ff68676665),
([w3,w4,w2,w1,w38,w0,w5,w6],dL 0x617f20f003066005016030048018014025,dS 0x7b1a1e275912332e6e28171b2d2203021f01200524,dH 0x78730bff796e0b02ff78730bff0c0b02ff78730b0aff03ff716b07ff776b07ff716b07ff6b0701ff76756e69ff74736908ff6c6a6908ff6a690908ff6b6a07ff706e6504ff72650403ff6c676503ff6506050403ff71706b65ff706a6965ff6f6e6602ff6d660201ff6c6866ff68660201ff6b686601ff6a696866ff68676665),
([w97,w3,w4,w2,w1,w0,w6],dL 0x21001006620e0f81f408901804804b028,dS 0x1b5b2717010c022418331f2831051a,dH 0x73720bff6e6b0603ff6e6b0603ff7169090705ff6d690905ff6d6b69060503ff6c680403ff6c680403ff6e6c6b0903ff6c680403ff70660a0702ff6f660a02ff6e6b0603ff6d69090502ff6c680403ff6765080701ff67650701ff6b6765060301ff6a69650501ff686765040301ff6766650201),
([w3,w4,w2,w1,w267,w0,w5,w6],dL 0x3404c01d0490bd006,dS 0x3b0c1233250f322e1a0d282d1703021f01200524,dH 0x737202ff720602ff746f06ff720602ff0602ff01ff780201ff0201ff0201ff776b0201ff737202ff76757069ff746f06ff0602ff0201ff737202ff71706505ff6f670605ff65060502ff0201ff6e6a6965ff6c040302ff6d660403ff68660403ff6c040302ff6b0201ff6a696866ff68676665),
([w268,w3,w4,w2,w1,w0,w5],dL 0x70820340e408903b03802102f02b,dS 0x331a1f032e54282d490d3b121b112401050f,dH 0x6e6d0aff767573090806ff6e6d0aff7675746b06ff6e6d0aff74736b090806ff7268060504ff71706d0402ff70680504ff70680504ff6f66060302ff6e6d670402ff67660302ff67660302ff67660302ff6a650701ff6d6a65070201ff6c650701ff6b6a65070601ff696865050401ff676665030201),
([w269,w3,w4,w2,w1,w0,w6],dL 0x2110070340b608208903b03802102f028,dS 0x3b1b270d02522817492b18331f202401051a,dH 0x6d0b0aff76750bff736d0aff75740b06ff736d0aff726c6a090706ff70680504ff716d690402ff70680504ff70680504ff6f66070302ff6e6d670402ff67660302ff67660302ff67660302ff6b650801ff6d6b65080201ff6c6b65080701ff6b6a650601ff696865050401ff676665030201)]
noncomputable def ptopD8 : List StD := ptopD8p0 ++ ptopD8p1 ++ ptopD8p2 ++ ptopD8p3 ++ ptopD8p4
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ptopC8x0 : levelOK ptopT ptopK ptopP 7 (ptopD7.map Prod.fst) ((ptopD8.drop (0*64)).take 64) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ptopC8x1 : levelOK ptopT ptopK ptopP 7 (ptopD7.map Prod.fst) ((ptopD8.drop (1*64)).take 64) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ptopC8x2 : levelOK ptopT ptopK ptopP 7 (ptopD7.map Prod.fst) ((ptopD8.drop (2*64)).take 64) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ptopC8x3 : levelOK ptopT ptopK ptopP 7 (ptopD7.map Prod.fst) ((ptopD8.drop (3*64)).take 64) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ptopC8x4 : levelOK ptopT ptopK ptopP 7 (ptopD7.map Prod.fst) ((ptopD8.drop (4*64)).take 64) = true := by decide +kernel
theorem ptopI8 : LevelN ptopR ptopT 8 ptopD8 := levelStep ptopB ptopW ptopQ ptopI7 (chunks 64 ptopD8 5 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact ptopC8x0
  · exact ptopC8x1
  · exact ptopC8x2
  · exact ptopC8x3
  · exact ptopC8x4
  ))
set_option maxHeartbeats 0 in
noncomputable def ptopD9 : List StD := [
([w14,w3,w4,w2,w1,w0,w5,w6],dL 0x2702502301802101e00e01d01602d02a007006005004003002001,dS 0xf2b0d180c27121f372224172f05343231030201,dH 0x786968120908ff776c69110e09ff766c68100e08ff7569670f0b09ff7468670f0b08ff6f6c670f0e0bff7369660d0c09ff7268660d0c08ff71660d0cff7167660d0c0bff690a09ff706e0aff6f6e0aff6e670aff6e660aff6d6b01ff680801ff6c6b01ff6b6701ff6b6601ff6a0a01ff690901ff680801ff0701ff67060501ff66040301ff0201ff6501),
([w3,w4,w270,w2,w1,w0,w5,w6],dL 0x4c04b04802f04703f049044040007005006003004030002016001,dS 0x2b1b1c18032712020f1a0d0c1f2e4228192d3835200134,dH 0x7972110aff7b7a71120f0bff797271110f0aff787370100c0bff7770100c0aff777170100f0cff766f0e0d0bff75726f0e0d0aff746f0e0dff74706f0e0d0cff730b03ff720a03ff710903ff70080703ff6f060503ff6c6704ff6e6704ff6d6704ff6c6704ff6c670402ff01ff6b6603ff6a6603ff696603ff686603ff68660301ff02ff6766650201),
([w36,w3,w4,w2,w1,w0,w5,w6],dL 0x4c04802104700e01d03001605004f007006005004003002001,dS 0x2b1b0d180c0312021f3724192d383551014f4b2f484705,dH 0x7a6a110908ff7b7a68110f09ff7969680f08ff786a67100c09ff776967100c08ff766867100f0cff73660e0d09ff7569660e0d08ff74660e0dff7367660e0d0cff716a0bff72710bff71680bff71670bff71660b0aff706b01ff6f6b01ff6e6b01ff6d6b01ff6d6b01ff6c6b0a01ff6a0901ff690801ff680701ff67060501ff66040301ff0201ff6501),
([w37,w3,w4,w2,w1,w0,w5,w6],dL 0x4b01802f01e03f04901605c05a007006005004003001002,dS 0x2b1c180d032712021f2e422820175105585622534601,dH 0x79691008ff7a6a680e09ff797768100e08ff786a670f0b09ff76670f0b08ff7776670f0e0bff756a660d0c09ff7469660d0c08ff73660d0cff7267660d0c0bff6f6e0aff716e0aff706e0aff6f6e0aff6f6e0aff6d6b01ff6b6901ff6b6801ff6b6701ff6b6601ff6c6b0a01ff6a0901ff690801ff680701ff67060501ff66040301ff0201ff6501),
([w46,w3,w4,w2,w1,w0,w5,w6],dL 0x6a02506602101d05903e00406b065007006005002016030001,dS 0x1b180c0d032a612e24281f46173d0605354f4c495d2001,dH 0x7b6a69110908ff7b6a68100e09ff7869680e08ff7a6a670f0d09ff7969670f0d08ff7877670f0e0dff76700aff75700aff70680aff71700aff726a660c0b09ff7469660c0b08ff73660c0bff72660c0bff71700aff6f6b01ff6e6b01ff6c6b01ff6b6701ff6d0a01ff6c6b01ff6a0901ff690801ff680701ff67060501ff0401ff66030201ff6501),
([w3,w4,w2,w19,w1,w0,w5,w6],dL 0x1400700500607907704b02f04904d030016003004002001,dS 0x2b183b1b0c321a312228030247192d0d36060124,dH 0x72710b0aff7873690c09ff72710b0aff77766e0c08ff72716e0b0a08ff706e69100908ff750c02ff720b02ff690f02ff740e0d02ff6d6c04ff716c0a04ff6d6c04ff6e6c04ff01ff736f650c07ff7271650b0a07ff706f650907ff6f6e650807ff060502ff6d6c0403ff6b6602ff6a6602ff696602ff686602ff03ff67660302ff66650201),
([w51,w3,w4,w2,w1,w0,w5,w6],dL 0x2508901002101d05903e00300408d08c007006005002016030001,dS 0xf2b0d180c2a612e2420461f192d36670132312f032805,dH 0x7b6a69110908ff7a6a68120f09ff796968110f08ff786a67100e09ff776967100e08ff776867100f0eff76700bff75700bff70680bff71700bff72660d0c09ff74660d0c08ff73660d0cff72660d0cff71700b0aff6f6b01ff6e6b01ff6b6801ff6d6b01ff6c6b0a01ff6b6601ff6a0901ff690801ff680701ff67060501ff0401ff66030201ff6501),
([w65,w3,w4,w2,w1,w0,w5,w6],dL 0x4b06602f04904704d004093091007006005001016030002,dS 0x2b1b180c0d03122e284702173d6735050f3322232401,dH 0x796a69100908ff7a79680e09ff766968100e08ff786a670f0d09ff7769670f0d08ff7675670f0e0dff71700aff74700aff71700aff70670aff726a660c0b09ff7369660c0b08ff72660c0bff72660c0bff71700aff6f6b01ff6e6b01ff6c6b01ff6b6701ff6d6b0a01ff6c6b01ff6a0901ff690801ff680701ff67060501ff0401ff66030201ff6501),
([w15,w3,w4,w2,w1,w0,w5,w6],dL 0xac02507c02100e05903e0060ae0ab007002004003016030001,dS 0xf2b0d27121f0c232e2420192d6c0201664d2f2805,dH 0x796968110908ff786967100e09ff7768670e08ff690a09ff73720aff72670aff766b690d09ff756b680f0d08ff746b670e0dff73720aff6f69660c0b09ff7168660c0b08ff70660c0bff660c0b0aff6f660c0bff6e6a01ff6d6a01ff6a6701ff6c0a01ff6b6a01ff6a6601ff690901ff680801ff670701ff0601ff050401ff66030201ff6501),
([w3,w4,w2,w1,w271,w0,w5,w6],dL 0x8204b02f0ba0b800706600300403001604803f04d006002001,dS 0x2b1b0d0f1c22181e48122a2e2403201f0228173d6c363505,dH 0x7b7978100e0dff7c7b77110f0eff7a7877100f0dff790e02ff780d02ff770c02ff766f0603ff756f0603ff746f0603ff01ff726c0b05ff736c0b05ff6d6c0b05ff720a0902ff6f6d6c060503ff6e6b0604ff716b0604ff706b0604ff70080702ff6f6e6b060403ff6d6c6b060504ff6a6502ff696502ff666502ff03ff68650302ff676502ff66650201),
([w53,w3,w4,w2,w1,w0,w5,w6],dL 0x8202100e06600505903e0060c20c0007002004003016030001,dS 0xf0d27121f230c2e2428173d6f360535323149022001,dH 0x7a6a110908ff796a68111009ff7969681008ff746a0dff75740dff74680dff786a670f0e09ff7769670f0e08ff76670f0eff75740d0aff71660c0b09ff73660c0b08ff72660c0bff71660c0b0aff71660c0bff706b01ff6f6b01ff6c6b01ff6e6b0a01ff6d6b01ff6c6b01ff6a0901ff690801ff680701ff0601ff67050401ff66030201ff6501),
([w29,w3,w4,w2,w1,w0,w5,w6],dL 0x4b01202f01103f04d0060cb0c8007001004003016030002,dS 0x2b1c1827122e22030228192d6f01243b1a0d1f05,dH 0x77681008ff7869670e09ff77681008ff76710aff68100a08ff71670e0aff7569660c09ff746866100c08ff7067660e0cff71660c0aff6f6a690f0b09ff736a680f0b08ff726f670f0e0bff716f0b0aff706f660d0c0bff6e6b01ff6d6b01ff6b6701ff6c6b0a01ff6b6601ff6b6a01ff690901ff680801ff670701ff0601ff66050401ff030201ff6501),
([w24,w3,w4,w2,w1,w0,w5,w6],dL 0xd102501000e01d05903e0070d20cf002006005004003016030001,dS 0x2b1c180c031b12020d1f2e28192d0435014f4e48474205,dH 0x766a69120a09ff7b766a110b0aff7a73690b09ff796a68100e0aff786968100e09ff7768100eff766a670f0aff7569670f09ff7473670f0bff726867100f0eff706a660d0c0aff7169660d0c09ff70660d0cff70660d0cff70660d0cff6f6b01ff6e6b01ff6d6b0b01ff6c6b01ff6c6b01ff6b6601ff6a0a01ff690901ff0801ff68070601ff67050401ff66030201ff6501),
([w3,w4,w2,w1,w0,w31,w5,w6],dL 0xe20d504b00500600300403104903001603803f04d007002001,dS 0x491c183b0327122f2e200228171a01040c1f3805,dH 0x776b100fff751102ff771002ff787103ff77710f03ff01ff7675681109ff746b68100f09ff0e0d02ff74710903ff73670a05ff72670a05ff0c0b02ff716e0503ff6e68670a0905ff6f6d0604ff706d0604ff080702ff6d0403ff6f6d0604ff6e6d67060504ff6c6502ff6b6502ff6a02ff690302ff686502ff676502ff66650201),
([w50,w3,w4,w2,w1,w0,w5,w6],dL 0xe603101000e01d05903e0070e70e5002006005004003016030001,dS 0xf2b180c27120d1f2e2817390538323103022001,dH 0x786a69120a09ff77720bff72690b09ff766a68100e0aff756968100e09ff68100e0bff746a67110f0aff736967110f09ff72670f0bff716867100f0eff6f660d0c0aff70660d0c09ff660d0c0bff6f660d0cff6f660d0cff6e6b01ff690901ff6d6b0b01ff6b6801ff6b6701ff6c6b01ff6a0a01ff690901ff0801ff68070601ff67050401ff66030201ff6501),
([w18,w3,w4,w2,w1,w0,w5,w6],dL 0x2503404b04901103f04d0070eb0e9001006005004003016030002,dS 0x49183b27332f3231030228192d3935010f1a0c1f2405,dH 0x73691009ff7a746a120b0aff73691009ff79786a0f0aff73691009ff757268110f0bff7774670d0aff7669100d09ff7571670d0bff7168670f0dff74706a0c0aff73691009ff70660c0bff7270660f0cff7170660e0d0cff6f6b01ff6e6b01ff6d6b0b01ff6c6b01ff6c6b01ff6b6601ff6a0a01ff690901ff0801ff68070601ff67050401ff66030201ff6501),
([w3,w4,w2,w1,w0,w5,w27,w6],dL 0x700500601400300403001602f04901103f04d0ef0ee002001,dS 0x3b234d121f322e31220302280f0d3d2d24,dH 0x690402ff700403ff01ff706904ff6d1102ff6e680903ff756904ff74100f02ff736e03ff6d6c680e0908ff706904ff710d0c02ff726e0603ff6d6b680906ff716c6b0806ff706904ff650b0a02ff6f6e0503ff6d6a650905ff6c6a650805ff6b6a65070605ff69660402ff03ff660302ff686602ff676602ff676602ff66650201),
([w54,w3,w4,w2,w1,w0,w5,w6],dL 0x2101000e01d05903e0ef002007006005004003016030001,dS 0x1c180c1b1a121f2e24283d2d4f2f03022001,dH 0x736a0aff736a0aff76720aff750f0d0aff74720d0aff746968100f0dff736a0aff72710e0aff706967100eff7068670f0e0dff6d0c0b0aff6f0c0b0aff6e660c0bff6d660c0bff6d660c0bff6a0a01ff6b0a01ff6b6901ff6c6b01ff6c6b01ff6b6601ff6a0a01ff0901ff690801ff68070601ff67050401ff66030201ff6501),
([w3,w4,w2,w1,w0,w5,w6,w98],dL 0x700500600300402f08204903001604c03f04d0ef002001,dS 0x2b1c660c27120d03322e24201f02281a1917,dH 0x1ff670302ff756703ff701002ff766e0b03ff756703ff730f0e02ff746e03ff73670903ff73706f0b0a09ff6a0d0c02ff726e0503ff71670503ff706a690b05ff6f6a690a0905ff6c080702ff6e680403ff6d060403ff6c680604ff6b680604ff6a6968060504ff03ff650301ff67650302ff666502ff666502ff666502ff66650201),
([w99,w3,w4,w2,w1,w0,w5,w6],dL 0x2108200e01d05903e0ef007006005004003016030001,dS 0x2b1c3b0c1b271a121f2e24280e1719322f03022001,dH 0x787309ff79750f09ff787309ff777509ff76730c09ff7669680f0e0cff75740d09ff73720d09ff7169670f0dff7168670e0d0cff6e0b0a09ff700b0a09ff6f660b0aff6e660b0aff6e660b0aff6b0901ff6d0901ff6c6b01ff6c6b01ff6c6b01ff6c6b01ff6a0901ff0901ff690801ff68070601ff67050401ff66030201ff6501),
([w3,w16,w4,w2,w1,w0,w5,w6],dL 0x11002311903b01810f10e00700600504d03e004001002016,dS 0xf2b0d180c3003805957220220172d051f472801,dH 0x78706f100b0aff77706e0d0bff766f6e0f0d0aff7572700e0c0bff74726f0c0aff74726e0d0cff686704ff6f0a04ff6e6704ff686704ff736601ff736601ff6e6601ff726601ff710401ff700b01ff6f0a01ff6e0901ff080701ff6d04ff6c01ff6b650605ff6a650605ff69650605ff69650605ff686704ff666501ff65030201),
([w3,w4,w2,w272,w1,w0,w5,w6],dL 0x4c08903804811212312000700500603f059002001003004030016,dS 0x2b1c18031b1a0d0c27126b442e3f80172d010502462024,dH 0x7a76110cff7b777512100dff7a767511100cff7977740f0e0dff78740f0e0cff78740f0eff770d02ff760c02ff750b02ff740a0902ff736704ff726704ff686704ff716704ff01ff706502ff6f6502ff666502ff6e6502ff03ff6d0402ff6c690807ff6b690807ff6a690807ff6a690807ff69060502ff68670403ff66650201),
([w56,w3,w4,w2,w1,w0,w5,w6],dL 0x8903b01811204d03e00300412a128007006005030001002016,dS 0x2b1a180c442e3f62172d0501471f2420323154032835,dH 0x79691108ff7a6a681009ff796968111008ff786a670f0e09ff7769670f0e08ff77670f0eff6e6d0bff6d690bff6d680bff6e6d0bff766b01ff756b01ff6c6b01ff746b01ff730b01ff72650d0c09ff71650d0c08ff70650d0cff6f650d0cff6e6d0b0aff6c6b01ff6a0901ff690801ff680701ff67060501ff0401ff6601ff65030201),
([w30,w3,w4,w2,w1,w0,w5,w6],dL 0x4c038011048059004134133007006005016001002030,dS 0x1b0d180c2227123062172d0301460228050f33252320,dH 0x7a690f0908ff7a690f09ff7968670e08ff7869660f0c09ff7768660c08ff766f660e0cff756c0aff746c0aff6d6c0aff6c660c0aff736b01ff736b01ff6b6701ff6b6601ff720a01ff716a690d0b09ff706a680d0b08ff6e6a0d0bff6f6e660d0c0bff6d6c0aff6b6a01ff690901ff680801ff670701ff66060501ff0401ff6501ff030201),
([w3,w47,w4,w2,w1,w0,w5,w6],dL 0x14102311203b01e00613d13c00703000400304d03e001002016,dS 0x2b1c6e271222020c23442e405a56546b28172d0501242035,dH 0x7b706f110aff7c706e0e0bff7b6f6e100e0aff7a740cff75740cff746e0cff79706d0f0d0bff786f6d0f0d0aff77766d0f0e0dff75740cff736601ff726601ff676601ff710c01ff6d6601ff700b01ff6f0a01ff6e0901ff0801ff6d070601ff6c01ff6b650504ff6a650504ff69650504ff68650504ff68650504ff676601ff65030201),
([w3,w4,w2,w1,w20,w0,w5,w6],dL 0x700d00300414804c147038002001005047059030016,dS 0xd2b1e1233222a3020403f0f322d312f0301022805,dH 0x6e6d0b0a09ff6e6d0b0aff796b6a0908ff6e0b02ff750902ff780f02ff6d690a05ff776905ff74690805ff01ff6e6d670b0a04ff7675670904ff746a670e0804ff730d0c02ff696705ff6f6602ff726602ff6a6602ff7102ff700502ff6f6602ff6e6d650b0a03ff6c6b650903ff6a68650803ff070602ff69680503ff6867650403ff66650201),
([w58,w3,w4,w2,w1,w0,w5,w6],dL 0x8202301a03b01e00500604d03e155154007030004003001002016,dS 0xf2b6e27120d230c30873f172d0528323122022001,dH 0x796a120908ff786a68120f09ff746968110f08ff77720dff73720dff680f0dff766a67100e09ff756967100e08ff746867100f0eff73720d0cff6f6b01ff716b01ff6b6801ff706b0c01ff6f6b01ff6e650b0a09ff6d650b0a08ff6c650b0aff6c650b0aff6c650b0aff6b6501ff6a0901ff690801ff680701ff0601ff67050401ff6601ff65030201),
([w66,w3,w4,w2,w1,w0,w5,w6],dL 0x4c11203804700604905915c15a007016004003001002030,dS 0x2b1c181e27122202442e87172d030120243b1a0d1f2805,dH 0x7a6a69100908ff7b6a68100e09ff7a69680e08ff796e0cff786e0cff6e680e0cff776a670f0d09ff7669670f0d08ff7574670f0e0dff6e670cff736b01ff726b01ff6c6b01ff716b0c01ff6b6701ff706a650b0a09ff6f69650b0a08ff6d650b0aff6e6d650b0aff6d650b0aff6c6b01ff6a0901ff690801ff680701ff0601ff67050401ff6601ff65030201),
([w3,w25,w4,w2,w1,w0,w5,w6],dL 0x16202301a01801e00716015f03000600500400304d03e001002016,dS 0x1b0d181c032b271202232e21285b56534624172d012038,dH 0x786e6d120bff7b766e0d0cff7a786d110d0bff796e6c0f0cff786d6c0f0bff77766c0f0dff756e6b100e0cff746d6b100e0bff736b100eff726c6b100f0eff6f6601ff716601ff70660d01ff6f6601ff6f6601ff6e0c01ff6d0b01ff0a01ff6c090801ff6b070601ff6a01ff69650504ff68650504ff67650504ff67650504ff67650504ff666501ff65030201),
([w3,w4,w2,w1,w0,w33,w5,w6],dL 0x500617004c16f00300403404804700200100702f059030016,dS 0x5418031b12332223020f3720210c1f172d01054224,dH 0x76700f0e0dff760f02ff740d02ff76730e05ff797305ff01ff786c0e0a09ff726c0a09ff111002ff77730905ff76706b0f0e08ff75746b0d08ff0c0b02ff73710805ff72716b0a0908ff706502ff6f6502ff6e02ff6d0502ff6c6502ff6b6502ff6a670403ff69670403ff070602ff68050403ff68670403ff68670403ff66650201),
([w57,w3,w4,w2,w1,w0,w5,w6],dL 0x17603401a01801e00704d03e178177030006005004003001002016,dS 0xf0d180c2b271223373a172d052442323103022001,dH 0x796a69120a09ff78750dff78750dff776a68110f0aff766968110f09ff75680f0dff746a67100e0aff736967100e09ff67100e0dff726867100f0eff6a0a01ff716b01ff706b0d01ff6b6801ff6b6701ff6f650c0b0aff6e650c0b09ff6d650c0bff6d650c0bff6d650c0bff6c6b01ff6a0a01ff690901ff0801ff68070601ff67050401ff6601ff65030201),
([w17,w3,w4,w2,w1,w0,w5,w6],dL 0x2303104c00701204804705917d17b016006005004003001002030,dS 0x543b123322232e3a28322d31030102200f1a0c1f2405,dH 0x716a69100a09ff716a100aff7a6f69120f09ff796a100d0aff6f69680d09ff766e680f0dff716a100aff7877690c09ff766c67110f0cff756c670d0cff726b01ff746b01ff736b0f01ff726b01ff726b01ff716a100aff706f690b09ff6d650f0bff6e6d650e0d0bff6d6c650c0bff6b6501ff6a0a01ff690901ff0801ff68070601ff67050401ff6601ff65030201),
([w3,w4,w2,w1,w0,w5,w100,w6],dL 0x70050060380030040890480470ef0ee00200104b059030016,dS 0x250d180c221b571f0323020f30172d3101052e37,dH 0x6d0802ff730807ff01ff736d08ff781102ff77690e07ff766d0a08ff6f100f02ff75690a07ff74706f0e0aff736d0908ff710d0c02ff726907ff716e0b09ff706f6e0b0a09ff6d650802ff07ff650702ff666502ff6c6502ff6c6502ff6b670403ff67060502ff6a69670403ff68670403ff68670403ff68670403ff66650201),
([w101,w3,w4,w2,w1,w0,w5,w6],dL 0x3b08901801e04d03e0ef030007006005004003001002016,dS 0x1b0d0f180c2712331f231130172d05372e2203022001,dH 0x7a780aff7a780aff7973100aff78770e0aff76730e0aff716968100eff750f0d0aff74730d0aff72670f0dff7168670f0e0dff700a01ff6a0a01ff6b6a01ff6f6a01ff6f6a01ff6e0c0b0aff6d0c0b0aff6c650c0bff6c650c0bff6c650c0bff6b6a01ff0a01ff0901ff690801ff68070601ff67050401ff6601ff65030201),
([w3,w4,w2,w1,w0,w5,w6,w28],dL 0x700500600300400d0020010ef038012048047059030016,dS 0x2b181f593322234414321a312f0301022805,dH 0x1ff6c0802ff6c6b08ff6a1002ff766d0807ff6c6b08ff700f0e02ff756d0805ff6c6b08ff716a690705ff740d0c02ff736d08ff726b08ff716a670b0704ff7069670504ff08ff660801ff6c0802ff6a6602ff6f6602ff6f6602ff650a0902ff6e6d0803ff6c6b650803ff6a68650703ff696865060503ff6867650403ff66650201),
([w59,w3,w4,w2,w1,w0,w5,w6],dL 0x3b01a01801e04d03e0ef007006005004003001002016,dS 0x1b0f181c27121f2344172d052832562203022001,dH 0x756a09ff787709ff756a09ff77760d09ff756a09ff7169680f0dff740e0c09ff730e0c09ff72670e0cff7168670e0d0cff6c0901ff6a0901ff6c6901ff706c01ff706c01ff6f0b0a09ff6e0b0a09ff6d650b0aff6d650b0aff6d650b0aff6c6501ff6b0901ff6a0901ff690801ff68070601ff67050401ff6601ff65030201),
([w3,w4,w62,w2,w1,w0,w5,w6],dL 0x18d03418a18900704701e00601603000100200404901d,dS 0xf2b0d1812636a7125231f282e242a023f172d030c360105,dH 0x7c76750f0d0cff7b76740e0dff7a75740e0cff796808ff696808ff696808ff6e6d03ff786d03ff6e6d03ff770803ff760d03ff750c03ff740b03ff7308ff7203ff716c0a09ff706c0a09ff6f6c0a09ff69680801ff6e6d03ff6c070603ff6b650201ff6a650201ff66650201ff6968666501ff66030201ff6705040301ff66650201),
([w3,w4,w2,w1,w13,w0,w5,w6],dL 0x820891ad1ab00704801803001600500600200100303f00e,dS 0x1b1c0f822203641a0d63282e2420236b172d1f0105,dH 0x78720f0dff7977100eff78720f0dff790e03ff780d03ff0c03ff776b07ff766b07ff756b07ff7407ff736703ff726703ff716703ff06ff700703ff6f6c0b0aff6e6c0b0aff6d6c0b0aff090803ff6c6b0706ff6a6703ff69650201ff68650201ff66650201ff050403ff66650201ff67650301ff66650201),
([w35,w3,w4,w2,w1,w0,w5,w6],dL 0x8203101000500604701e1b31af007003016030001002004,dS 0xd18792e6b322d312f030c1f240f3322022001,dH 0x726a100908ff726a1009ff7769680f08ff766d0dff6e6d0dff6e6d0dff6a100901ff690801ff6c6801ff750d01ff726a1009ff7469660b0a08ff6b660b0aff6e6d0dff736c01ff726a1009ff7170690e08ff6f68650f0eff6e6d0d0cff6c6501ff6b660b0aff6a0901ff690801ff680701ff0601ff6701ff66050401ff65030201),
([w23,w3,w4,w2,w1,w0,w5,w6],dL 0x8903401a00603f00e1b81b6007004016030001002003,dS 0x2b127932312223172d022a013b1a0d1f2805,dH 0x72690f08ff766a680e09ff72690f08ff6a0c09ff690f0c08ff70680cff6d6c01ff756c01ff6d6c01ff740c01ff736a660d09ff72690f08ff7168660e0dff70660cff6d6c01ff6f6a650b0a09ff6e69650b0a08ff6b650b0aff6b650b0aff6d6c01ff6b650b0aff6a0901ff690801ff680701ff0601ff6701ff66050401ff65030201),
([w3,w4,w7,w2,w1,w0,w5,w6],dL 0xf61190ee0030060050160301c40f300706600100200404701e,dS 0x681827127d23282e17320f2d311a2f0d030c01022024,dH 0x716e6d1108ff7a716b0907ff6e6c6b0807ff797069100906ff6e6a690806ff6a690706ff786703ff776703ff76670703ff756703ff700903ff0f0803ff0e03ff750d0c03ff07ff74650201ff73650201ff66650201ff6a6965060201ff676503ff650b0a03ff72717009ff6f6e6d08ff6c6b6807ff6a696806ff686703ff05040301ff66650201),
([w3,w4,w2,w1,w0,w104,w5,w6],dL 0x1121cd0891cc00500600703001603803b00200300103f00e,dS 0x2b0d183b0f1a1c0361027d2e242225282046172d35471f0105,dH 0x78770e0dff7a0f04ff770d04ff7d6f0aff776f0e0aff7c0aff7b7a79100fff78770e0dff760c0b04ff706f0aff686704ff756704ff7404ff730a04ff686704ff6e6d0706ff726d0706ff6e090804ff71706f6d06ff6e6d0706ff6c6704ff6b650201ff6a650201ff6905040301ff66650201ff66650201ff6867666501ff66650201),
([w105,w3,w4,w2,w1,w0,w5,w6],dL 0x1d803406600704701e02f0211d71d6003006005016030001002004,dS 0xf68180c032a61982e24281f46172d2f0d055933022001,dH 0x7b6968120a09ff7a6b0fff6c6b0fff79776911100aff787768111009ff776b0fff766f01ff756f01ff746f0f01ff706f01ff71660e0d0aff7368660e0d09ff72660e0d0bff71660e0dff706f01ff6e69650c0b0aff6d68650c0b09ff6c6b6a650bff6a650c0bff650c0b01ff6a650c0bff690a01ff680901ff0801ff070601ff6701ff66050401ff65030201),
([w34,w3,w4,w2,w1,w0,w5,w6],dL 0x8900701a00d11203f00e1df1dd004006005016030001002003,dS 0x2b1c183b252712982e24220328172d02015b1a0c1f05,dH 0x79681109ff7a77690e0aff79681109ff7877690d0aff6f6867110d09ff766f670e0dff756b01ff746b01ff736b1001ff6b6701ff716e0f0e0aff726e680f0e09ff71706e0f0eff6f6e670f0e0dff6e6b01ff6d69650c0b0aff6c68650c0b09ff6a650c0bff6a650c0bff6b6501ff6a650c0bff690a01ff680901ff0801ff67070601ff6601ff050401ff65030201),
([w3,w4,w2,w1,w0,w5,w22,w6],dL 0x70050060ef0300160ee01a11200200300103f00e,dS 0x1a0f2f3b710d322e572422030c28172d12610105,dH 0xb04ff720b08ff780804ff77720bff760e04ff737008ff75720bff6d0d0c04ff747008ff736d6c06ff720b04ff08ff670804ff686704ff6c6704ff726f6b0b07ff6b0a0904ff71706b0807ff6f6e6b07ff6d6c6b0706ff6b6704ff6a650201ff6505040301ff69650201ff66650201ff66650201ff6867666501ff66650201),
([w61,w3,w4,w2,w1,w0,w5,w6],dL 0x3106607c04704b01e0ef003007006005016030001002004,dS 0x1b18031228171a310561240f2223022001,dH 0x756a0aff756a0aff6f6e0aff740f0e0aff6f6e0aff73680f0eff6a0a01ff6c0a01ff726c01ff6c6801ff710d0b0aff6f6e0aff6b660d0bff71660f0d0bff6c6601ff706a0c0aff6f6e0aff6d6965100cff6d68650f0e0cff6c650c01ff6b66650d0c0bff6a0a01ff0901ff690801ff68070601ff6701ff66050401ff65030201),
([w3,w4,w2,w1,w0,w5,w6,w273],dL 0x70050060ef03001601a08204c11200200300103f00e,dS 0x1b0d0f1c6a1a30592e2403280c172d272a0105,dH 0x770c04ff720c04ff74720cff760f04ff75700cff74720cff6b0e0d04ff73700cff726b0c06ff6d6b0806ff0cff670c04ff72670c04ff686704ff6b670804ff710b0a04ff706e6c0907ff6f6c0907ff6e6c0907ff6d6c6b080706ff686704ff6505040301ff6a650201ff69650201ff66650201ff66650201ff6867666501ff66650201),
([w44,w3,w4,w2,w1,w0,w5,w6],dL 0x3106604701e0ef007006005016030001002004,dS 0x2b1833641b321a312f032a27240f2223022001,dH 0x717009ff77720d09ff717009ff76720c09ff717009ff6e69680d0cff6c0901ff750901ff6d6c01ff746c01ff737209ff717009ff6b660b0aff6e68660c0b0aff6d6c01ff737209ff717009ff6f69650dff6e68650cff6d6c01ff6b660b0aff6a0901ff0901ff690801ff68070601ff6701ff66050401ff65030201),
([w3,w4,w2,w8,w1,w0,w5,w6],dL 0x17f0f500507c0040031841f200701603011200100200604901d,dS 0x69181e6d2712320f2e311a222b02281f172d030105,dH 0x73706f110aff736e6d0b09ff79706d0a09ff786703ff776703ff76670903ff100b03ff6f0a03ff0f03ff09ff75736a0b06ff746f6a0e0a06ff6c6a0906ff6a6703ff6a0d0c03ff73726b0bff71706f0aff6e6d6b09ff6b6703ff080703ff6c6b6a06ff69650201ff68650201ff66650201ff676503ff6505040301ff66650201ff66650201),
([w3,w4,w2,w1,w0,w106,w5,w6],dL 0x1fc0820661fb00300400703001604801800200500102f021,dS 0x226e036d1b0f12331a0225232e24530c2028172d2f0d0105,dH 0x787574100f0dff781004ff750d04ff78670f0aff68670aff7c0aff7b6d04ff716d04ff7a04ff790a04ff787773100f0eff7675740e0dff730c0b04ff72670aff716d04ff6c6b0706ff706b0706ff6c090804ff6f6b070601ff6e6d04ff6c6b0706ff6a650201ff69650201ff6605040301ff6867666501ff66650201ff66650201ff66650201),
([w103,w3,w4,w2,w1,w0,w5,w6],dL 0x20403111200703803b04901d203201005004003016030001002006,dS 0xf696e9a271202232e24222b20172d0c4801053b4d032835,dH 0x7c6968120a09ff72710fff7b710fff7a6c01ff6d6c01ff790f01ff78766911100aff777668111009ff76710fff756c01ff7069660e0d0aff7468660e0d09ff737271660dff660e0d01ff70660e0dff6f69650c0b0aff6e650c0b09ff6a650c0bff6d6c01ff6b650c0bff6a650c0bff690a01ff680901ff0801ff6701ff070601ff66050401ff65030201),
([w32,w3,w4,w2,w1,w0,w5,w6],dL 0x708201001406604801820c1e6006004003016030001002005,dS 0x1b0d181e9a123325282e172d052f030201200f4e0c2a24,dH 0x7b69100a09ff7b69100aff7a75680e09ff796d01ff786d01ff776d1101ff6c6966100d0aff7675680d09ff746c660e0dff6d6601ff7369650c0b0aff7268650c0b09ff6a650c0bff6d6501ff6c66650d0c0bff716b690f0e0aff706b0f0e09ff6f6e6b0f0eff6d6b01ff6c6b660f0e0dff6a650c0bff690a01ff680901ff0801ff6701ff66070601ff65050401ff030201),
([w3,w4,w2,w1,w0,w5,w274,w6],dL 0x70ef0ee00300403001600200500101000608906604804b018,dS 0x1b220f2771282e201e02171a4d0c1f050124,dH 0x741009ff76100fff06ff767410ff751109ff6b6a0fff74691009ff0fff690f09ff6e6909ff73680504ff6d0e0d09ff726a68050402ff6d680504ff6d690905ff71650301ff650c0b09ff7065030201ff6f650301ff6e6909ff6d6865040301ff6c660702ff660a090802ff6b6a66070502ff67660702ff696766060201ff686766050402ff676665030201),
([w45,w3,w4,w2,w1,w0,w5,w6],dL 0x3411204901d0ef005007004003016030001002006,dS 0x3b120d820f321c312202172d0c1e0125031f2805,dH 0x74730aff74730aff76710e0aff780a01ff6b0a01ff6c6b01ff74730aff77710d0aff766f670e0dff756b01ff74730aff72710aff7069660eff6c6b01ff6f67660dff6e0c0b0aff6d0c0b0aff6a650c0bff6c6b01ff6a650c0bff6a650c0bff0a01ff0901ff690801ff6801ff67070601ff66050401ff65030201),
([w3,w4,w2,w1,w0,w5,w6,w21],dL 0x70030040300160020010ef005010066048018,dS 0xf2b6a3322286e17661a31052f1801021f2024,dH 0x770605ff0605ff6e6d06ff730d05ff766f06ff6e6d06ff06ff6a0605ff6d0605ff716a05ff680c0b05ff756f06ff746d06ff73686703ff6a6805ff650a0905ff72060201ff6e6d06ff66650201ff716a05ff686765030201ff69080705ff706f0604ff6e6d690604ff6c6b6904ff6a69050401ff6968670403ff66650201),
([w60,w3,w4,w2,w1,w0,w5,w6],dL 0x3411204c11904901d0ef007004003016030001002006,dS 0x1c12020f32246e20172d18013b1a0d031f3005,dH 0x776a09ff747309ff776a09ff6d0901ff6a0901ff716d01ff747309ff760e0c09ff75670e0cff6d6701ff747309ff6a660d09ff7269660f0dff716d01ff7067660e0d0cff6f0b0a09ff6e0b0a09ff6c650b0aff6d6501ff6c650b0aff6c650b0aff6b0901ff6a0901ff690801ff6801ff67070601ff66050401ff65030201),
([w3,w4,w2,w1,w0,w5,w107,w6],dL 0xef0050060030040ee03108903403001603803b00200700102f021,dS 0x1c0f3b0c1a692712021f032e542028172d4a0d0105,dH 0x1204ff77120dff790d04ff771204ff0dff670d04ff78776f120aff6f111004ff76750d0aff746704ff73700c0bff710f0e04ff72700d0c0bff71670b04ff71706f0c0b0aff6c6b0706ff6b090804ff6e6b0706ff6d6704ff6c6b0706ff6c6b0706ff6a650201ff6605040301ff69650201ff6867666501ff66650201ff66650201ff66650201),
([w9,w3,w4,w2,w1,w0,w5,w6],dL 0x890230ef2110070ee0050060030040300b601600204b001028,dS 0x3b4d6933325428171c310d0f1b23031f0224200501,dH 0x6d0f0cff6e6d0fff6f0d0cff796d0fff78700cff776f6b06ff6e6d0fff76700cff6f6a691106ff6b6a6911ff756d0fff71700cff746f671006ff736b6710ff7369671110ff726d0f03ff71700cff6f66650603ff6c666503ff6a66651103ff6866651003ff6e6d0f0e0601ff0d0cff0c06ff6c6b0b0a0601ff6a6909080601ff686707060501ff666504030201),
([w3,w4,w2,w1,w0,w5,w6,w108],dL 0x50060030040ef21208203403001603803b00200700102f021,dS 0x1b18025b0f331a6823032e552028172d492b0105,dH 0x780d04ff0d04ff73720dff0dff670d04ff730d04ff6f111004ff770d0aff73720dff716704ff760f0e04ff75740dff73720d0cff716704ff706f0b0aff6c090804ff6c6b0706ff6e6b0706ff6d6704ff6c6b0706ff6c6b0706ff6605040301ff6a650201ff69650201ff6867666501ff66650201ff66650201ff66650201),
([w10,w3,w4,w2,w1,w0,w5,w6],dL 0x8204c0250070ef2130f50050060030040300160020e400102b,dS 0x3b59336823281b3231492b1a1c0c031f0224200501,dH 0x6d0d0bff6f0e0bff6e6d0dff79720bff6e6d0dff6f6c6b1103ff78720bff776d0dff766f6903ff756b6911ff73720bff716d0dff6f68671003ff6c6b671110ff746a6710ff73720bff716d0dff706f650f03ff6b6665110fff6966650fff676665100fff0e0bff6e6d0d0c0301ff0b03ff6c6b0a090301ff6a6908070301ff686706050301ff666504030201)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ptopC9x0 : levelOK ptopT ptopK ptopP 8 (ptopD8.map Prod.fst) ((ptopD9.drop (0*64)).take 64) = true := by decide +kernel
theorem ptopI9 : LevelN ptopR ptopT 9 ptopD9 := levelStep ptopB ptopW ptopQ ptopI8 (chunks 64 ptopD9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact ptopC9x0
  ))
set_option maxHeartbeats 0 in
noncomputable def ptopD10 : List StD := [
([w3,w4,w2,w1,w0,w5,w6],dL 0xef0f50ee,dS 0x2b183b271233232e222817320f2d311a2f0d030c021f01200524,dH 0x73706f0301ff7e737202ff706f6d01ff7d7c7202ff706f6b01ff766d6c6bff7b737202ff7a796f01ff766d6a69ff786b6a69ff75737202ff77706f01ff766d6765ff756c6b65ff756a6965ff74737202ff71706f01ff6e6d6866ff6c6b6866ff6a696866ff68676665)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ptopC10x0 : levelOK ptopT ptopK ptopP 9 (ptopD9.map Prod.fst) ((ptopD10.drop (0*64)).take 64) = true := by decide +kernel
theorem ptopI10 : LevelN ptopR ptopT 10 ptopD10 := levelStep ptopB ptopW ptopQ ptopI9 (chunks 64 ptopD10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact ptopC10x0
  ))
theorem ptopL : LowN ptopR ptopT 11 := lowSearch ptopB ptopI10 (by decide +kernel)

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
theorem excludes : Impossible true graph 10 theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := ptopL q bank built hit
  omega
theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  intro t h
  obtain ⟨C,legal,hs,correct⟩ := h
  obtain ⟨k,hk,run⟩ := physicalSigned C legal correct
  have hc : C.gates.countP (fun q => !isNot q) ≤ C.gates.length := List.countP_le_length
  have hs' : C.gates.length ≤ t := hs
  by_contra hlt
  exact excludes k (by omega) run

end PEqualNP.Outside.V_meta_113153__k11_aux

theorem PEqualNP.Outside.V_meta_113153__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919372340222607839490664859776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919372340222607839490664859776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_113153__k11_aux.upper, PEqualNP.Outside.V_meta_113153__k11_aux.lower⟩
