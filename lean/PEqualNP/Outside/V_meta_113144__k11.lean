import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113144__k11_aux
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

def target (x : Fin 7 → Bool) : Bool := (340282366918744002355614228035097591808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def wit : Circuit := ⟨[⟨GateOp.and, [0, 1]⟩, ⟨GateOp.or, [7, 2]⟩, ⟨GateOp.and, [8, 3]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.and, [10, 4]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.and, [8, 12]⟩, ⟨GateOp.or, [13, 5]⟩, ⟨GateOp.and, [11, 3]⟩, ⟨GateOp.or, [15, 6]⟩, ⟨GateOp.and, [14, 16]⟩], 17⟩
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
def w0 : Nat := dw 0xf0f0f0f0f0f0f0f0
def w1 : Nat := dw 0xff00ff00ff00ff00
def w2 : Nat := dw 0xaaaaaaaaaaaaaaaa
def w3 : Nat := dw 0xffff0000ffff0000
def w4 : Nat := 0xffffffffffffffff0000000000000000
def w5 : Nat := dw 0xffffffff00000000
def w6 : Nat := dw 0xcccccccccccccccc
def w7 : Nat := dw 0xffffffffcccccccc
def w8 : Nat := dw 0xfafa0000fafa0000
def w9 : Nat := dw 0xfafafafafafafafa
def w10 : Nat := 0xffffffff0000000000000000
def w11 : Nat := 0xaaaaaaaaaaaaaaaa0000000000000000
def w12 : Nat := dw 0xa0a0a0a0a0a0a0a
def w13 : Nat := dw 0xfffffffff0f0f0f0
def w14 : Nat := 0xffffffffcccccccc0000000000000000
def w15 : Nat := dw 0xffffffffaaaaaaaa
def w16 : Nat := dw 0x5050505050505050
def w17 : Nat := dw 0xfa000000fa000000
def w18 : Nat := 0xf0f00000f0f00000ffff0000ffff0000
def w19 : Nat := dw 0xcccccccc
def w20 : Nat := 0xffffffffaaaaaaaa0000000000000000
def w21 : Nat := 0xf0f0f0f0f0f0f0f00000000000000000
def w22 : Nat := dw 0x3232323232323232
def w23 : Nat := dw 0xffffffffc8c8c8c8
def w24 : Nat := dw 0x2222222222222222
def w25 : Nat := dw 0xfcfcfcfcfcfcfcfc
def w26 : Nat := 0x55555555555555550000000000000000
def w27 : Nat := dw 0xfa00fa00fa00fa00
def w28 : Nat := 0xfffffffffafafafa0000000000000000
def w29 : Nat := dw 0xaaaaaaaa88888888
def w30 : Nat := 0xf0f0f0f0f0f0f0f0000000000000000
def w31 : Nat := dw 0xa0a0a0a0a0a0a0a0
def w32 : Nat := dw 0x3030303030303030
def w33 : Nat := dw 0xeeeeeeeeeeeeeeee
def w34 : Nat := 0x33333333333333330000000000000000
def w35 : Nat := dw 0xfafafafac8c8c8c8
def w36 : Nat := dw 0xffffccccffffcccc
def w37 : Nat := dw 0xc8c8c8c8c8c8c8c8
def w38 : Nat := dw 0xfa00fa00fa00fa
def w39 : Nat := dw 0xaaaaaaaa
def w40 : Nat := 0x33330000ffff0000ffff0000
def w41 : Nat := dw 0xff000000ff000000
def w42 : Nat := 0xff00ff00ff00ff000000000000000000
def w43 : Nat := 0xff00ff00ff00ff00
def w44 : Nat := 0xffffffffffffffffffffffff00000000
def w45 : Nat := dw 0xaaaa0000aaaa0000
def w46 : Nat := dw 0xf0f00000f0f00000
def w47 : Nat := 0xffffffffaaaaaaaaffffffff00000000
def w48 : Nat := 0xfafafafafafafafa0000000000000000
def w49 : Nat := dw 0xfafafafaf8f8f8f8
def w50 : Nat := dw 0xfffff0f0fffff0f0
def w51 : Nat := 0xeeeeeeeeeeeeeeee0000000000000000
def w52 : Nat := dw 0x22222222
def w53 : Nat := 0xafafafafafafafaf0000000000000000
def w54 : Nat := 0x5500550055005500ff00ff00ff00ff00
def w55 : Nat := dw 0xf0f0f0f0
def w56 : Nat := 0xfffffffff0f0f0f00000000000000000
def w57 : Nat := dw 0xffffaaaaffffaaaa
def w58 : Nat := 0xffffffffeeeeeeee0000000000000000
def w59 : Nat := dw 0xf0f0f0f0c0c0c0c
def w60 : Nat := 0x5050505050505050f0f0f0f0f0f0f0f0
def w61 : Nat := 0xf0000000f0000000ff000000ff000000
def w62 : Nat := 0xffaaffaaffaaffaaff00ff00ff00ff00
def w63 : Nat := dw 0xf0f0f0f0c0c0c0c0
def w64 : Nat := 0xfafafafafafafafaf0f0f0f0f0f0f0f0
def w65 : Nat := dw 0xaaaaaaaaa8a8a8a8
def w66 : Nat := dw 0xffff0000fcfc0000
def w67 : Nat := dw 0xfffffffffcfcfcfc
def w68 : Nat := 0xfffffffffcfcfcfc0000000000000000
def w69 : Nat := dw 0x30303030
def w70 : Nat := dw 0xff00ff00
def w71 : Nat := dw 0xf000f000f000f000
def w72 : Nat := 0xffffffff33333333ffffffff00000000
def w73 : Nat := 0x5050505050505050fafafafafafafafa
def w74 : Nat := 0xaaaaaaaaaaaaaaaa
def w75 : Nat := 0xfafafafafafafafa
def w76 : Nat := 0xf0f0f0f0f0f0f0f0
def w77 : Nat := dw 0x5555555544444444
def w78 : Nat := 0xa0a0a0a0a0a0a0aaaaaaaaaaaaaaaaa
def w79 : Nat := 0xffaa0000ffaa0000ff000000ff000000
def w80 : Nat := 0xffffffffffccffccff00ff00ff00ff00
def w81 : Nat := dw 0xaaa0aaa0aaa0aaa
def w82 : Nat := 0xaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0a
def w83 : Nat := 0xccccccccccccccccfcfcfcfcfcfcfcfc
def w84 : Nat := 0xffffffff00000000fffffffff0f0f0f0
def w85 : Nat := dw 0xfffffffffafa0000
def w86 : Nat := 0xf5f5f5f5f5f5f5f50000000000000000
def w87 : Nat := 0x3030000030300000ffff0000ffff0000
def w88 : Nat := dw 0xfafafafaeaeaeaea
def w89 : Nat := 0xc0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0
def w90 : Nat := 0xf0000000f0000000ff000000ff0000
def w91 : Nat := dw 0xffffa0a0ffffa0a0
def w92 : Nat := dw 0x5555505055555050
def w93 : Nat := dw 0xaaaa0000aaaa
def w94 : Nat := dw 0xcccc0000cccc
def w95 : Nat := dw 0xf0f00000f0f0
def w96 : Nat := dw 0x5555555500000000
def w97 : Nat := dw 0xf0f0f0f00000000
def w98 : Nat := dw 0xeeeeeeee
def w99 : Nat := 0xeeeeeeee0000000000000000
def w100 : Nat := dw 0xffffffff22222222
def w101 : Nat := 0xffffffffdddddddd0000000000000000
def w102 : Nat := dw 0xffffffffa0a0a0a0
def w103 : Nat := 0xaaaaaaaa0000000000000000
def w104 : Nat := dw 0x32323232
def w105 : Nat := 0xaaaaaaaaaaaaaaaa8888888888888888
def w106 : Nat := 0xffffffffffffffffcccccccccccccccc
def w107 : Nat := 0xaaaaaaaaaaaaaaaa00aa00aa00aa00aa
def w108 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaa00000000
def w109 : Nat := dw 0xffffffff50505050
def w110 : Nat := 0x555555550000000000000000
def w111 : Nat := 0x8888888888888888aaaaaaaaaaaaaaaa
def w112 : Nat := 0xfafafafafafafafaaaaaaaaaaaaaaaaa
def w113 : Nat := dw 0xfcfcfcfc
def w114 : Nat := 0xfcfcfcfcfcfcfcfc0000000000000000
def w115 : Nat := dw 0x5555555554545454
def w116 : Nat := 0xfcfcfcfc0000000000000000
def w117 : Nat := dw 0xffffffff30303030
def w118 : Nat := 0xffffffffcfcfcfcf0000000000000000
def w119 : Nat := dw 0x5050505070707070
def w120 : Nat := dw 0xa0a0a0a2a2a2a2a
def w121 : Nat := dw 0xffffffffeeeeeeee
def w122 : Nat := dw 0x5555555550505050
def w123 : Nat := 0xfffffffff0f0f0f0ffffffff00000000
def w124 : Nat := dw 0xfaaafaaafaaafaaa
def w125 : Nat := 0xf000f000f000f000ff00ff00ff00ff00
def w126 : Nat := 0xfffffffffffffffffa000000fa000000
def w127 : Nat := dw 0xe0e0e0e0e0e0e0e0
def w128 : Nat := dw 0xe0e0e0e0e0e0e0e
def w129 : Nat := dw 0xeecceecceecceecc
def w130 : Nat := dw 0x2a2a2a2a2a2a2a2a
def w131 : Nat := dw 0xa8a8a8a8a8a8a8a8
def w132 : Nat := dw 0x5454545454545454
def w133 : Nat := dw 0xaafaaafaaafaaafa
def w134 : Nat := dw 0xafaaafaaafaaafaa
def w135 : Nat := dw 0xa0aaa0aaa0aaa0aa
def w136 : Nat := dw 0xcfcccfcccfcccfcc
def w137 : Nat := dw 0xaaaaaa00aaaaaa
def w138 : Nat := dw 0x8888888888888888
def w139 : Nat := dw 0xaa00aa00aa00aa00
def w140 : Nat := dw 0xffaaffaaffaaffaa
def w141 : Nat := dw 0xaa00aa00aa00aa
def w142 : Nat := dw 0x5500550055005500
def w143 : Nat := dw 0xc0c0c0c0c0c0c0c0
def w144 : Nat := dw 0x3300330033003300
def w145 : Nat := dw 0xfff0fff0fff0fff0
def w146 : Nat := dw 0xf000f000f000f0
def w147 : Nat := dw 0xf000f000f000f00
def w148 : Nat := dw 0xff000000ff00
def w149 : Nat := dw 0xfffffafafffffafa
def w150 : Nat := dw 0xfffffafa00000000
def w151 : Nat := dw 0xf0f0a0a0f0f0a0a
def w152 : Nat := dw 0xecececececececec
def w153 : Nat := dw 0xaaaaaaaa00000000
def w154 : Nat := dw 0xff0fff0fff00ff00
def w155 : Nat := 0x1100110011001100ff00ff00ff00ff00
def w156 : Nat := 0xffffffff222222220000000000000000
def w157 : Nat := 0xdddddddddddddddd0000000000000000
def w158 : Nat := 0xffffffffa0a0a0a00000000000000000
def w159 : Nat := 0xa0a0a0a0a0a0a0a00000000000000000
def w160 : Nat := dw 0x5a5a5a5a5a5a5a5a
def w161 : Nat := dw 0xffffffff32323232
def w162 : Nat := dw 0xfffffffffafafafa
def w163 : Nat := dw 0xfefeccccfefecccc
def w164 : Nat := dw 0x3232000032320000
def w165 : Nat := dw 0xfa000000fa0000
def w166 : Nat := dw 0xfafa0000
def w167 : Nat := 0xfafa0000fafa00000000000000000000
def w168 : Nat := 0x505ffff0505ffff0000000000000000
def w169 : Nat := dw 0xffff0000fafa0000
def w170 : Nat := dw 0xfafafafa
def w171 : Nat := 0xfffffffffafafafaffffffff00000000
def w172 : Nat := 0xfafa0000fafa0000ffff0000ffff0000
def w173 : Nat := 0xaa00aa00aa00aaaaaaaaaaaaaaaaaa
def w174 : Nat := dw 0xffffffff0a0a0a0a
def w175 : Nat := 0xf5f5f5f50000000000000000
def w176 : Nat := dw 0xa0a0a0a
def w177 : Nat := 0xafafafaf0000000000000000
def w178 : Nat := 0x5000500050005000ff00ff00ff00ff00
def w179 : Nat := dw 0xf0f0f0f0a0a0a0a
def w180 : Nat := 0xf0f0f0f0f5f5f5f50000000000000000
def w181 : Nat := 0xf0f0f0f0a0a0a0affffffffaaaaaaaa
def w182 : Nat := 0xffffffffffaaffaaff00ff00ff00ff00
def w183 : Nat := dw 0xcccccccceeeeeeee
def w184 : Nat := dw 0x3030303032323232
def w185 : Nat := dw 0xf0f0f0f0fafafafa
def w186 : Nat := 0x5555555550505050fffffffff0f0f0f0
def w187 : Nat := dw 0xaaaaaaaafafafafa
def w188 : Nat := 0xafafafafafafafafaaaaaaaaaaaaaaaa
def w189 : Nat := 0xf0f00000f0f00000fafa0000fafa0000
def w190 : Nat := 0xf5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0
def w191 : Nat := 0xaaaaaaaa88888888ffffffffcccccccc
def w192 : Nat := 0xffffffff303030300000000000000000
def w193 : Nat := 0xcfcfcfcfcfcfcfcf0000000000000000
def w194 : Nat := 0x55555555777777770000000000000000
def w195 : Nat := 0xf0f0f0f3f3f3f3f0000000000000000
def w196 : Nat := 0xf0f0f0f0c0c0c0c0ffffffffcccccccc
def w197 : Nat := 0xf0f0f0f0000000000000000
def w198 : Nat := 0xffffffffc0c0c0c0fffffffff0f0f0f0
def w199 : Nat := dw 0xfaaa0000faaa0000
def w200 : Nat := dw 0xaaaaaaaaa0a0a0a0
def w201 : Nat := 0xaaaaaaaaafafafaf0000000000000000
def w202 : Nat := dw 0x3333333330303030
def w203 : Nat := 0xffff0000f0f00000ffff0000ffff0000
def w204 : Nat := 0xf0f00000ffff0000ffff0000
def w205 : Nat := 0xff0fff0fff0fff0fff00ff00ff00ff00
def w206 : Nat := 0xa0a00000a0a00000aaaa0000aaaa0000
def w207 : Nat := 0xa0aaaaa0a0aaaaa0000aaaa0000aaaa
def w208 : Nat := 0xfcfcccccfcfcccccffffccccffffcccc
def w209 : Nat := 0x30300000303000003333000033330000
def w210 : Nat := 0xfffffffff0f00000ffffffffffff0000
def w211 : Nat := 0xffffffffffffffffaaaaaaaaaaaaaaaa
def w212 : Nat := 0x33333333333333332222222222222222
def w213 : Nat := 0x333333330000000000000000
def w214 : Nat := 0xfffffffffffffffff0f0f0f0f0f0f0f0
def w215 : Nat := 0xaaaaaaaaaaaaaaaafafafafafafafafa
def w216 : Nat := 0x11001100ff00ff00ff00ff00
def w217 : Nat := 0x5ffffff05ffffff0000000000000000
def w218 : Nat := dw 0xfaaaaaaafaaaaaaa
def w219 : Nat := 0xffff0000ffaa0000ff000000ff000000
def w220 : Nat := 0x30300000ffff0000ffff0000
def w221 : Nat := 0x33000000ff000000ff0000
def w222 : Nat := 0xa8a88888a8a88888aaaa8888aaaa8888
def w223 : Nat := dw 0xff88ff88ff88ff88
def w224 : Nat := dw 0x7700770077007700
def w225 : Nat := dw 0x5f5f00005f5f0000
def w226 : Nat := dw 0x44cc44cc44cc44cc
def w227 : Nat := dw 0xffaa0000ffaa0000
def w228 : Nat := dw 0xffaa0000ffaa
def w229 : Nat := dw 0xfafaf0f0fafaf0f0
def w230 : Nat := dw 0x5050f0f05050f0f0
def w231 : Nat := dw 0xff00aa00ff00aa00
def w232 : Nat := dw 0xff00aa00ff00aa
def w233 : Nat := dw 0xeaeaeaeaeaeaeaea
def w234 : Nat := dw 0xffc0ffc0ffc0ffc0
def w235 : Nat := dw 0x3f003f003f003f00
def w236 : Nat := dw 0xffffc0c0ffffc0c0
def w237 : Nat := dw 0x3f3f00003f3f0000
def w238 : Nat := dw 0xeeaaeeaaeeaaeeaa
def w239 : Nat := dw 0x22aa22aa22aa22aa
def w240 : Nat := dw 0xaa88aa88aa88aa88
def w241 : Nat := dw 0x5544554455445544
def w242 : Nat := dw 0xf0c0f0c0f0c0f0c0
def w243 : Nat := dw 0xf0c0f0c0f0c0f0c
def w244 : Nat := dw 0xffcc0000ffcc0000
def w245 : Nat := dw 0xffcc0000ffcc
def w246 : Nat := dw 0xaaaaeeeeaaaaeeee
def w247 : Nat := dw 0xaaaa2222aaaa2222
def w248 : Nat := dw 0xff00ffccff00ffcc
def w249 : Nat := dw 0xff003300ff003300
def w250 : Nat := dw 0xbbbbaaaabbbbaaaa
def w251 : Nat := dw 0x8888aaaa8888aaaa
def w252 : Nat := dw 0xf3f3f0f0f3f3f0f0
def w253 : Nat := dw 0xc0c0f0f0c0c0f0f0
def w254 : Nat := dw 0xaa0aaa0aaa0aaa0a
def w255 : Nat := dw 0xffff00f0ffff00f0
def w256 : Nat := dw 0xff0f0000ff0f0000
def w257 : Nat := dw 0xc0ccc0ccc0ccc0cc
def w258 : Nat := dw 0xfafaaaaafafaaaaa
def w259 : Nat := dw 0xa0aaaaa0a0aaaaa
def w260 : Nat := dw 0xaaaaa0a0aaaaa0a0
def w261 : Nat := dw 0xccccc0c0ccccc0c0
def w262 : Nat := dw 0x3333303033333030
def w263 : Nat := dw 0xff00f000ff00f000
def w264 : Nat := dw 0xff00f000ff00f0
def w265 : Nat := dw 0xffaaaaaaffaaaaaa
def w266 : Nat := dw 0xffccccccffcccccc
def w267 : Nat := dw 0xcccccc00cccccc
def w268 : Nat := dw 0xfff0f0f0fff0f0f0
def w269 : Nat := dw 0xf0f0f000f0f0f0
def w270 : Nat := dw 0xaaaaaa00aaaaaa00
def w271 : Nat := dw 0x5555550055555500
def w272 : Nat := dw 0x4444444444444444
def w273 : Nat := dw 0x5555000055550000
def w274 : Nat := dw 0xc0c0c0c0c0c0c0c
def w275 : Nat := dw 0xcc00cc00cc00cc00
def w276 : Nat := dw 0xffccffccffccffcc
def w277 : Nat := dw 0xcc00cc00cc00cc
def w278 : Nat := dw 0xcccc0000cccc0000
def w279 : Nat := dw 0x3333000033330000
def w280 : Nat := dw 0xf0f00000f0f0000
def w281 : Nat := dw 0xffffff00ffffff00
def w282 : Nat := dw 0xff000000ff0000
def w283 : Nat := dw 0xecec0000ecec
def w284 : Nat := dw 0xffff3232ffff3232
def w285 : Nat := dw 0xfafac8c8fafac8c8
def w286 : Nat := dw 0x5f5f5f5f00000000
def w287 : Nat := dw 0xfafa0000fafa
def w288 : Nat := dw 0xfafafafa00000000
def w289 : Nat := dw 0x505050500000000
def w290 : Nat := dw 0xffff0a0affff0a0a
def w291 : Nat := dw 0xf5f5f5f500000000
def w292 : Nat := dw 0xffff5050ffff5050
def w293 : Nat := dw 0xafafafaf00000000
def w294 : Nat := dw 0xf0f0fafaf0f0fafa
def w295 : Nat := dw 0xfafafafaf0f0f0f0
def w296 : Nat := dw 0xffaaffaaff00ff00
def w297 : Nat := dw 0xf5f5f5f5f0f0f0f0
def w298 : Nat := dw 0x5550555055505550
def w299 : Nat := dw 0xaaaafafaaaaafafa
def w300 : Nat := dw 0xfafafafaaaaaaaaa
def w301 : Nat := dw 0xafafafafaaaaaaaa
def w302 : Nat := dw 0xf0f0f0f000000000
def w303 : Nat := dw 0xff00ff0000000000
def w304 : Nat := dw 0xf000f000ff00ff00
def w305 : Nat := dw 0xffff00ff00000000
def w306 : Nat := dw 0x7070707070707070
def w307 : Nat := dw 0xfefe0000fefe0000
def w308 : Nat := 0xfefefefefefefefe0000000000000000
def w309 : Nat := 0xefefefefefefefef0000000000000000
def w310 : Nat := 0xffeeffeeffeeffeeff00ff00ff00ff00
def w311 : Nat := 0xffffffffeeeeeeeeffffffff00000000
def w312 : Nat := 0xeeeeeeeeeeeeeeee00ee00ee00ee00ee
def w313 : Nat := 0xeeeeeeeeeeeeeeeeeeeeeeee00000000
def w314 : Nat := 0xfdfdfdfdfdfdfdfd0000000000000000
def w315 : Nat := dw 0xffffffffd0d0d0d0
def w316 : Nat := 0x2f2f2f2f2f2f2f2f0000000000000000
def w317 : Nat := 0xffffffff22222222ffffffff00000000
def w318 : Nat := 0xffffffffddddddddffffffff00000000
def w319 : Nat := 0xecececececececec0000000000000000
def w320 : Nat := 0xffffffffa0a0a0a0ffffffff00000000
def w321 : Nat := 0xfafafafafafafafa5050505050505050
def w322 : Nat := dw 0xfafafafa32323232
def w323 : Nat := 0xfafafafafafafafac8c8c8c8c8c8c8c8
def w324 : Nat := 0xc8c8c8c8c8c8c8c8fafafafafafafafa
def w325 : Nat := 0xa0a0a0a0a0a0a0afafafafafafafafa
def w326 : Nat := 0xfafafafafafafafa0a0a0a0a0a0a0a0a
def w327 : Nat := dw 0x500ff000500ff00
def w328 : Nat := 0xfffffffffffffffffafa0000fafa0000
def w329 : Nat := 0xfafa0000fafa0000
def w330 : Nat := dw 0x3333333332323232
def w331 : Nat := 0xfafafafa0000000000000000
def w332 : Nat := 0xcdcdcdcdcdcdcdcdcccccccccccccccc
def w333 : Nat := 0xfafafafafafafafa00fa00fa00fa00fa
def w334 : Nat := 0xfafafafafafafafafafafafa00000000
def w335 : Nat := 0xfffffffff5f5f5f50000000000000000
def w336 : Nat := 0xf5f50000f5f50000ffff0000ffff0000
def w337 : Nat := 0xffffffff000000000a0a0a0a
def w338 : Nat := 0xfffffffff5f5f5f5ffffffff00000000
def w339 : Nat := 0xa0a0a0a0a0a0a0aff0aff0aff0aff0a
def w340 : Nat := 0xf5f5f5f5f5f5f5f5f5f5f5f500000000
def w341 : Nat := 0xffffffffafafafaf0000000000000000
def w342 : Nat := 0xffafffafffafffafff00ff00ff00ff00
def w343 : Nat := 0xffffffffafafafafffffffff00000000
def w344 : Nat := 0x5050505050505050ff50ff50ff50ff50
def w345 : Nat := 0xafafafafafafafafafafafaf00000000
def w346 : Nat := dw 0xfaf00000faf00000
def w347 : Nat := dw 0xffffffff88888888
def w348 : Nat := 0xcccccccc88888888ffffffffaaaaaaaa
def w349 : Nat := 0xcccccccceeeeeeee0000000000000000
def w350 : Nat := 0xf0f0f0f0fafafafa0000000000000000
def w351 : Nat := 0xf0f0f0fafafafaf0000000000000000
def w352 : Nat := 0xeeeeeeee00000000cccccccc
def w353 : Nat := 0xffffffff50505050fffffffff0f0f0f0
def w354 : Nat := 0x5555555555555555aaaaaaaaaaaaaaaa
def w355 : Nat := 0xfffffffffcfcfcfcffffffff00000000
def w356 : Nat := 0xffffffff00000000fffffffffcfcfcfc
def w357 : Nat := 0xababababababababaaaaaaaaaaaaaaaa
def w358 : Nat := 0xa8a8a8a8a8a8a8a8aaaaaaaaaaaaaaaa
def w359 : Nat := 0xfcfc0000fcfc0000ffff0000ffff0000
def w360 : Nat := 0xfcfcfcfcfcfcfcfc00fc00fc00fc00fc
def w361 : Nat := 0xfcfcfcfcfcfcfcfcfcfcfcfc00000000
def w362 : Nat := dw 0xffffffff8a8a8a8a
def w363 : Nat := 0x75757575757575750000000000000000
def w364 : Nat := 0xffffffff30303030ffffffff00000000
def w365 : Nat := 0xffffffffcfcfcfcfffffffff00000000
def w366 : Nat := dw 0xffffffffc0c0c0c0
def w367 : Nat := 0xffffffff88888888ffffffffaaaaaaaa
def w368 : Nat := 0xeaeaeaeaeaeaeaeafafafafafafafafa
def w369 : Nat := 0x2a2a2a2a2a2a2a2a0a0a0a0a0a0a0a0a
def w370 : Nat := 0xccccccccc0c0c0c0fffffffff0f0f0f0
def w371 : Nat := dw 0x2222222232323232
def w372 : Nat := 0xaaaaaaaafafafafa0000000000000000
def w373 : Nat := 0x55555555f5f5f5f50000000000000000
def w374 : Nat := 0xccccccccfcfcfcfc0000000000000000
def w375 : Nat := 0x32323232323232322222222222222222
def w376 : Nat := 0xffffffff0a0a0a0affffffffaaaaaaaa
def w377 : Nat := 0xfcfcfcfc00000000cccccccc
def w378 : Nat := 0xf0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0
def w379 : Nat := 0xf0f0000000000000ffff0000
def w380 : Nat := 0xf0f00000f0f000000000000000000000
def w381 : Nat := 0xf0f00000f0f00000fff00000fff00000
def w382 : Nat := dw 0xfefefefefefefefe
def w383 : Nat := dw 0x1010101010101010
def w384 : Nat := 0xeeeeeeeeeeeeeeee
def w385 : Nat := 0x11111111111111110000000000000000
def w386 : Nat := dw 0x2020202020202020
def w387 : Nat := dw 0xf2f2f2f2f2f2f2f2
def w388 : Nat := dw 0x202020202020202
def w389 : Nat := dw 0xd0d0d0d0d0d0d0d0
def w390 : Nat := 0x22222222222222220000000000000000
def w391 : Nat := dw 0xa0a0a0a0
def w392 : Nat := 0x5f5f5f5f5f5f5f5f0000000000000000
def w393 : Nat := 0x5050505050505050000000000000000
def w394 : Nat := dw 0xcececececececece
def w395 : Nat := 0xa0a0a0a0a0a0a0a0000000000000000
def w396 : Nat := 0xffffffffffffffff0a0a0a0a0a0a0a0a
def w397 : Nat := dw 0xdcdcdcdcdcdcdcdc
def w398 : Nat := dw 0x50505050
def w399 : Nat := 0x50505050505050500000000000000000
def w400 : Nat := 0xffffffffffffffff5050505050505050
def w401 : Nat := dw 0xfaf0faf0faf0faf0
def w402 : Nat := dw 0x50f050f050f050f0
def w403 : Nat := dw 0xddccddccddccddcc
def w404 : Nat := dw 0xf5f0f5f0f5f0f5f0
def w405 : Nat := dw 0xa0f0a0f0a0f0a0f0
def w406 : Nat := dw 0x3333333322222222
def w407 : Nat := dw 0xf0f0f0f0a0a0a0a0
def w408 : Nat := dw 0xf0f0f0f050505050
def w409 : Nat := 0xffffffff555555550000000000000000
def w410 : Nat := 0xeeeeeeeeeeeeeeeecccccccccccccccc
def w411 : Nat := 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
def w412 : Nat := 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a
def w413 : Nat := 0xffffffff00000000aaaaaaaa
def w414 : Nat := 0xcccccccccccccccceeeeeeeeeeeeeeee
def w415 : Nat := 0xf0f0f0f0f0f0f0f0fafafafafafafafa
def w416 : Nat := 0xf0f0f0f0f0f0f0f05050505050505050
def w417 : Nat := 0xddddddddddddddddcccccccccccccccc
def w418 : Nat := 0xa0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0
def w419 : Nat := 0xffffffff55555555ffffffff00000000
def w420 : Nat := 0xfcfcfcfcfcfcfcfc
def w421 : Nat := 0x3030303030303030000000000000000
def w422 : Nat := dw 0xbabababababababa
def w423 : Nat := dw 0x8a8a8a8a8a8a8a8a
def w424 : Nat := 0x30303030303030300000000000000000
def w425 : Nat := dw 0xbbaabbaabbaabbaa
def w426 : Nat := dw 0x88aa88aa88aa88aa
def w427 : Nat := dw 0xf3f0f3f0f3f0f3f0
def w428 : Nat := dw 0xc0f0c0f0c0f0c0f0
def w429 : Nat := 0x55555555555555554444444444444444
def w430 : Nat := 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0
def w431 : Nat := 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c
def w432 : Nat := 0xbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa
def w433 : Nat := 0xf3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0
def w434 : Nat := dw 0xfcccfcccfcccfccc
def w435 : Nat := dw 0xaaaaaaaa0a0a0a0a
def w436 : Nat := dw 0xccccccccfcfcfcfc
def w437 : Nat := 0xf0f0f0f00000000000000000
def w438 : Nat := 0xffffffff0f0f0f0f0000000000000000
def w439 : Nat := 0xfcfcfcfcfcfcfcfccccccccccccccccc
def w440 : Nat := 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0
def w441 : Nat := 0x55555555555555555050505050505050
def w442 : Nat := 0x33333333333333333030303030303030
def w443 : Nat := 0xa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaa
def w444 : Nat := 0xcfcfcfcfcfcfcfcfcccccccccccccccc
def w445 : Nat := 0xffffffff0f0f0f0fffffffff00000000
def w446 : Nat := dw 0xaaaaaaaaffaaffaa
def w447 : Nat := dw 0xaaaaaaaa00aa00aa
def w448 : Nat := dw 0xccccccccffccffcc
def w449 : Nat := dw 0xf0f0f0f0fff0fff0
def w450 : Nat := dw 0xf0f0f0f000f000f0
def w451 : Nat := 0xffaaffaaffaaffaaaaaaaaaaaaaaaaaa
def w452 : Nat := 0xffccffccffccffcccccccccccccccccc
def w453 : Nat := 0xfff0fff0fff0fff0f0f0f0f0f0f0f0f0
def w454 : Nat := 0xf000f000f000f0f0f0f0f0f0f0f0f0
def w455 : Nat := 0xaaaaaaaaaaaaaaaaffaaffaaffaaffaa
def w456 : Nat := 0xccccccccccccccccffccffccffccffcc
def w457 : Nat := 0xf0f0f0f0f0f0f0f0fff0fff0fff0fff0
def w458 : Nat := 0xf0f0f0f0f0f0f0f000f000f000f000f0
def w459 : Nat := 0x55555555555555555555555500000000
def w460 : Nat := 0x33333333333333333333333300000000
def w461 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f000000000
def w462 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f00000000
def w463 : Nat := 0xffee0000ffee0000ff000000ff000000
def w464 : Nat := dw 0xfe00cc00fe00cc00
def w465 : Nat := dw 0xff00ff00fa000000
def w466 : Nat := 0x33333333333333333232000032320000
def w467 : Nat := 0xff00ff00ff00ff00fa000000fa000000
def w468 : Nat := 0xffffffff00000000fafa0000
def w469 : Nat := 0xfa000000fa000000ff00ff00ff00ff00
def w470 : Nat := dw 0xff000000fa000000
def w471 : Nat := 0xfa000000fa000000ff000000ff000000
def w472 : Nat := 0xffaf0000ffaf0000ff000000ff000000
def w473 : Nat := dw 0xf0f0f0f2a2a2a2a
def w474 : Nat := 0xf0000000f0000000fa000000fa0000
def w475 : Nat := 0x3000000030000000ff000000ff000000
def w476 : Nat := 0x3000000030000000ff000000ff0000
def w477 : Nat := dw 0x5555555570707070
def w478 : Nat := 0xff000000f0000000ff000000ff0000
def w479 : Nat := 0xf0000000ff000000ff0000
def w480 : Nat := 0xfaaaaaaafaaaaaaafa000000fa000000
def w481 : Nat := dw 0xfafafafad8d8d8d8
def p3_T : Nat := 0xffc8e0c0ffc8e0c0ffc8e0c0ffc8e0c0
def p3_R : List Nat := [0, 1, 2, 3, 4]
def p3_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,5,13),(4,3,19)]
theorem p3_B : baseOK p3_T p3_R p3_E = true := by decide +kernel
def p3_Z : List SliceD := []
theorem p3_Y : ∀ s ∈ p3_Z, SliceN p3_R p3_T s := by intro s h; cases h
noncomputable def p3_C : List (Nat × List (Nat × Nat × Nat)) := []
def p3_P : List (Nat × Nat) := [(18,19),(5,7),(2,6),(3,7),(5,13),(4,6),(5,6),(7,12),(16,24),(12,13),(3,19),(10,19),(3,13),(6,12),(9,19),(6,18),(9,13),(1,19),(8,24),(18,26),(9,25),(4,7),(10,26),(3,6),(5,19),(17,19),(12,24),(12,28),(17,25),(2,7),(20,28),(17,24),(12,14),(4,13),(10,14),(9,24),(18,22),(2,19),(20,22),(11,13),(0,6),(4,14),(6,20),(6,10),(1,13),(2,22),(11,19),(0,24)]
noncomputable def p3_K : List CutV := p3_C.map (mkCut p3_Z)
theorem p3_W : ∀ c ∈ p3_K, CutP p3_R p3_T c := cutsGood p3_Y (by decide +kernel)
theorem p3_Q : p3_P.all (sepOK p3_T) = true := by decide +kernel
def p3_D3 : List StD := []
theorem p3_I3 : LevelN p3_R p3_T 3 p3_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p3_D4 : List StD := [
mkSt [w2,w6,w0,w223,w3] 0x27a372ea61c3c3834302c100c1c24182814200900700,
mkSt [w224,w2,w6,w0,w3] 0x2ea400221c03c4440203428080410240100580,
mkSt [w2,w6,w127,w1,w3] 0x232a6ea61d83c4c4028200818040048100d00600,
mkSt [w128,w2,w6,w1,w3] 0x376f6a61dd848441024143c400c340004280900680,
mkSt [w2,w6,w0,w1,w91] 0x3721aeb61d8283c346024205c04000848101500680,
mkSt [w225,w2,w6,w0,w1] 0x2ae800262401040483c4434040828002500580,
mkSt [w2,w37,w0,w1,w3] 0x232a6ea61d868344048105c042428200c1500600,
mkSt [w22,w2,w0,w1,w3] 0x229c00261c0286420403c100408240100500,
mkSt [w2,w129,w0,w1,w3] 0x2772aea61d83c403464287c08040020480c1500680,
mkSt [w226,w2,w0,w1,w3] 0x2b1ee9e6258282420643408043c0010401500600,
mkSt [w2,w6,w0,w1,w227] 0x3b6b2ea61d87068448040007c0c04102428081500700,
mkSt [w228,w2,w6,w0,w1] 0x26a40021d808040100c04200814240100500,
mkSt [w2,w6,w229,w1,w3] 0x276b2e9a61c3c648040100c04488c2420081500680,
mkSt [w230,w2,w6,w1,w3] 0x2aa0001d9804844803c08042840240100500,
mkSt [w2,w6,w0,w231,w3] 0x276b2e9a61c90444c40200804288c0014100d00680,
mkSt [w232,w2,w6,w0,w3] 0x2eaa21c018090640824044c400014102100580,
mkSt [w6,w233,w0,w1,w3] 0x229c00261c02864100c684c0440002500500,
mkSt [w130,w6,w0,w1,w3] 0x229e61d999890644c0824041410400100500,
mkSt [w2,w6,w0,w234,w3] 0x22a261c000028644c8868344010002500500,
mkSt [w235,w2,w6,w0,w3] 0x2a64001dd809064402034081004240100500,
mkSt [w2,w6,w0,w1,w236] 0x1d9a1d80000284c3c481040002500400,
mkSt [w237,w2,w6,w0,w1] 0x2a580021d804080483c64280804002500500,
mkSt [w131,w6,w0,w1,w3] 0x32ea61d999420908898809c24041008001500600,
mkSt [w132,w6,w0,w1,w3] 0x2e9e6259994209064800824141040000500580,
mkSt [w6,w238,w0,w1,w3] 0x26daa5a1e14902420643408040010401500580,
mkSt [w239,w6,w0,w1,w3] 0x2e9e6259994209064800824041040001500580,
mkSt [w240,w6,w0,w1,w3] 0x2e9e61d9998489098800824042840140100580,
mkSt [w241,w6,w0,w1,w3] 0x2a5e16199944c90640824801040000500500,
mkSt [w2,w6,w242,w1,w3] 0x225a1d8000090284c08482040002500480,
mkSt [w243,w2,w6,w1,w3] 0x32ea661d9944c9880241490400c1000040900600,
mkSt [w2,w6,w0,w1,w244] 0x2e9e61d9994489044800824042840001500580,
mkSt [w245,w2,w6,w0,w1] 0x2198001dd80406c80082844240100400,
mkSt [w246,w6,w0,w1,w3] 0x1e5a1d80000906410084c0440002500480,
mkSt [w247,w6,w0,w1,w3] 0x229e61d999890644c0824041410400100500,
mkSt [w2,w6,w0,w248,w3] 0x26aa22000009020640430100834002500500,
mkSt [w2,w6,w0,w249,w3] 0x2e9e6259994209064340824041040001500580,
mkSt [w250,w6,w0,w1,w3] 0x2e9e6259994209064800824041040001500580,
mkSt [w251,w6,w0,w1,w3] 0x2e9e61d9994209098800824041040001500580,
mkSt [w2,w6,w252,w1,w3] 0x2e9e61d9994209098800824041040001500580,
mkSt [w2,w253,w6,w1,w3] 0x2a61d9800002064809008100440240100500,
mkSt [w133,w6,w0,w1,w3] 0x2a5a1d80000486864800c280440002500500,
mkSt [w254,w6,w0,w1,w3] 0x2a601c199804890408024280800640500500,
mkSt [w2,w6,w0,w1,w255] 0x2a22661ddd848803c2404201040001500500,
mkSt [w2,w6,w0,w1,w256] 0x2e9e6259994483c64800824042840001500580,
mkSt [w134,w6,w0,w1,w3] 0x2e9e6259994709064800824041040001500580,
mkSt [w135,w6,w0,w1,w3] 0x2ea5e1d9994209088806424041008001500580,
mkSt [w2,w136,w0,w1,w3] 0x32ea62599944c908864804024041008001500600,
mkSt [w2,w257,w0,w1,w3] 0x2e9e6259994209064800824041040001500580,
mkSt [w6,w0,w258,w1,w3] 0x2eea4021d8048243c648004002814084100580,
mkSt [w259,w6,w0,w1,w3] 0x2e9e6259994209064800824041040001500580,
mkSt [w260,w6,w0,w1,w3] 0x2ea5e1d9994209088806424041008001500580,
mkSt [w92,w6,w0,w1,w3] 0x2e9e6259994209064800c24141040000500580,
mkSt [w2,w261,w0,w1,w3] 0x2aee6259994901064800824042040001500580,
mkSt [w262,w2,w0,w1,w3] 0x2ea40021d80209088648040100408240100580,
mkSt [w2,w6,w0,w263,w3] 0x26a5e1d99949020806424041008001500500,
mkSt [w264,w2,w6,w0,w3] 0x32ee66001c040643024044c483c0014102100600,
mkSt [w6,w0,w1,w265,w3] 0x26a6001d9807024906480100004084100500,
mkSt [w137,w6,w0,w1,w3] 0x2e9e6259994209064800824041040001500580,
mkSt [w2,w0,w1,w266,w3] 0x2a61d980000644c809040100408240100500,
mkSt [w267,w2,w0,w1,w3] 0x2e9a65a1e14209024648008041000401500580,
mkSt [w2,w6,w1,w268,w3] 0x2ea265d9994907864088024041040001500580,
mkSt [w269,w2,w6,w1,w3] 0x2a60001d9802064809008100440240100500,
mkSt [w270,w6,w0,w1,w3] 0x2ea4201ddc0489040802420b80800640500580,
mkSt [w271,w6,w0,w1,w3] 0x2a5e16199942090640824801040000500500]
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
mkSt [w138,w2,w6,w0,w1,w3] 0x27b27726e2a4e1d83c34402024280c0400181410480900700,
mkSt [w2,w6,w33,w0,w1,w3] 0x27a6a42b72ea61d83c4c401428200824180400480c1100700,
mkSt [w24,w2,w6,w0,w1,w3] 0x27a2b63262ea61d83c4c48545010400424001428200900700,
mkSt [w272,w2,w6,w0,w1,w3] 0x27b3672a62ea61d83c444054584c081400240428100d00700,
mkSt [w31,w2,w6,w0,w1,w3] 0x27a7372e69ce61d83c34644800100c04245c0828201500700,
mkSt [w2,w6,w0,w9,w1,w3] 0x26a7a76b02ea61d86c0834404810005c04240c28142100700,
mkSt [w12,w2,w6,w0,w1,w3] 0x27e5f9eb72ea61d86c3420741428700c6400240848100500780,
mkSt [w16,w2,w6,w0,w1,w3] 0x26b2b72a6dea61d83440746c78081424000c28041100680,
mkSt [w139,w2,w6,w0,w1,w3] 0x279e75f2dea61cd83c34480014501040247c2004280900700,
mkSt [w2,w6,w0,w1,w140,w3] 0xebb5ee9b2ea61d8203c80404800100c04247c28081500700,
mkSt [w141,w2,w6,w0,w1,w3] 0x2bb2b72ae1ea61d83c80408428100c0400242048081500700,
mkSt [w142,w2,w6,w0,w1,w3] 0x2ba29f6b2dea61d83c40840c4820888024100028080500700,
mkSt [w45,w2,w6,w0,w1,w3] 0x23e1f9f72ea60dd83c8024200c14287064008c4808100500780,
mkSt [w2,w6,w0,w1,w3,w57] 0x3ce63adf72e9a61c489044804024200804288c0010140d00780,
mkSt [w93,w2,w6,w0,w1,w3] 0x27f3b7ae61ea61d8906480409428100c0424004820081500780,
mkSt [w273,w2,w6,w0,w1,w3] 0x2635fb726dea61d88040940c4820909800282410080500700,
mkSt [w2,w143,w6,w0,w1,w3] 0x2b2aea50e1c000006c484c640804409c2810240100600,
mkSt [w2,w6,w0,w25,w1,w3] 0xf83dcd62d4941ce039c28109088409880649c2404482008140140800,
mkSt [w274,w2,w6,w0,w1,w3] 0x2726a6c0002a61c06ca0284c086404404810002500600,
mkSt [w32,w2,w6,w0,w1,w3] 0x26a6b2c0002a61c04ca06c10400408642820240100600,
mkSt [w2,w275,w6,w0,w1,w3] 0x2fe7b72ea61dddc090441040584c88802404341428080100780,
mkSt [w2,w6,w0,w1,w276,w3] 0x12b2cdea61c00000109048044c0880342840002500600,
mkSt [w277,w2,w6,w0,w1,w3] 0x2b22ae00002a61c090a4284c080480104840002500600,
mkSt [w144,w2,w6,w0,w1,w3] 0x2b22ae00002a61c090a4481040804c042808240100600,
mkSt [w2,w278,w6,w0,w1,w3] 0x262f26ea61c000000440284c906448a81008002500600,
mkSt [w2,w6,w0,w1,w3,w36] 0x3221edea61c00000489004284c0864a81040002500600,
mkSt [w94,w2,w6,w0,w1,w3] 0x2b1ee9e66660dd8090444c24280804644810400100600,
mkSt [w279,w2,w6,w0,w1,w3] 0x1faf72eaaaa1c18090444c402404482064281410080100700,
mkSt [w2,w6,w71,w0,w1,w3] 0x33372ea6261dddd8086c10406480240420ac28001500680,
mkSt [w2,w6,w0,w1,w145,w3] 0x3fb72ea2261dddd84878206808ac80642404402810001500780,
mkSt [w146,w2,w6,w0,w1,w3] 0x3771adaaaa8e1d806cb0802414100804402028640100680,
mkSt [w147,w2,w6,w0,w1,w3] 0x23b6f2eaaaa1d8006cb080642414482040100828040100700,
mkSt [w2,w6,w46,w0,w1,w3] 0x33a772e2a61ddc18286c789080089824043c1040001500700,
mkSt [w2,w6,w0,w1,w3,w50] 0x34eb2e822601ddd828086c1080642404903c20001500680,
mkSt [w95,w2,w6,w0,w1,w3] 0x2725edc0002a61c0b4806c10080490282064240100600,
mkSt [w280,w2,w6,w0,w1,w3] 0x2725edc0002a61c0b480282090646c081004002500600,
mkSt [w2,w6,w0,w41,w1,w3] 0x3b72e0ea429dc1d810482090648008240428b840001500700,
mkSt [w2,w6,w0,w1,w3,w281] 0x3b722e26a681ddd828104890648008240420b840001500700,
mkSt [w148,w2,w6,w0,w1,w3] 0x3722dec0002a61c0bc90644810408020280804240100680,
mkSt [w282,w2,w6,w0,w1,w3] 0x3631edc0002a61c0bc40802820906448100804002500680]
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
mkSt [w2,w6,w0,w1,w3] 0x4412e7b9076b09080640c046c4c40281048200024081540800]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p3_C6x0 : levelOK p3_T p3_K p3_P 5 (p3_D5.map Prod.fst) ((p3_D6.drop (0*64)).take 64) = true := by decide +kernel
theorem p3_I6 : LevelN p3_R p3_T 6 p3_D6 := levelStep p3_B p3_W p3_Q p3_I5 (chunks 64 p3_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p3_C6x0
  ))
theorem p3_L : LowN p3_R p3_T 7 := lowSearch p3_B p3_I6 (by decide +kernel)
def p2_T : Nat := 0xffffc800e000c000ffffc800e000c000
def p2_R : List Nat := [0, 1, 2, 3, 4, 5]
def p2_E : List (Nat × Nat × Nat) := [(0,28,29),(1,12,14),(2,10,14),(3,6,14),(4,13,29),(5,11,43)]
theorem p2_B : baseOK p2_T p2_R p2_E = true := by decide +kernel
theorem p2_S0 : SliceN p2_R p2_T (0xff00ff00ff00ff00ff00ff00ff00ff00,7,[0, 1, 2, 4, 5]) := mkSlice (w:=8) p2_B p3_B p3_L (by decide +kernel)
def p2_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,7,[0, 1, 2, 4, 5])]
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
mkSt [w2,w6,w0,w1,w3,w5] 0x1]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p2_C7x0 : levelOK p2_T p2_K p2_P 6 (p2_D6.map Prod.fst) ((p2_D7.drop (0*64)).take 64) = true := by decide +kernel
theorem p2_I7 : LevelN p2_R p2_T 7 p2_D7 := levelStep p2_B p2_W p2_Q p2_I6 (chunks 64 p2_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p2_C7x0
  ))
theorem p2_L : LowN p2_R p2_T 8 := lowSearch p2_B p2_I7 (by decide +kernel)
def p6_T : Nat := 0xfa88fa88fa88fa88fa88fa88fa88fa88
def p6_R : List Nat := [0, 1, 2, 3]
def p6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,1,9)]
theorem p6_B : baseOK p6_T p6_R p6_E = true := by decide +kernel
def p6_Z : List SliceD := []
theorem p6_Y : ∀ s ∈ p6_Z, SliceN p6_R p6_T s := by intro s h; cases h
noncomputable def p6_C : List (Nat × List (Nat × Nat × Nat)) := []
def p6_P : List (Nat × Nat) := [(8,9),(1,3),(0,3),(3,6),(2,7),(2,3),(3,5),(1,7),(6,12),(1,9),(5,9),(0,12)]
noncomputable def p6_K : List CutV := p6_C.map (mkCut p6_Z)
theorem p6_W : ∀ c ∈ p6_K, CutP p6_R p6_T c := cutsGood p6_Y (by decide +kernel)
theorem p6_Q : p6_P.all (sepOK p6_T) = true := by decide +kernel
def p6_D2 : List StD := []
theorem p6_I2 : LevelN p6_R p6_T 2 p6_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p6_D3 : List StD := [
mkSt [w2,w6,w0,w1] 0x31aea682c1c141008282420180c040100600]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p6_C3x0 : levelOK p6_T p6_K p6_P 2 (p6_D2.map Prod.fst) ((p6_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p6_I3 : LevelN p6_R p6_T 3 p6_D3 := levelStep p6_B p6_W p6_Q p6_I2 (chunks 64 p6_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p6_C3x0
  ))
theorem p6_L : LowN p6_R p6_T 4 := lowSearch p6_B p6_I3 (by decide +kernel)
def p5_T : Nat := 0xffaa8080ffaa8080ffaa8080ffaa8080
def p5_R : List Nat := [0, 1, 2, 3, 4]
def p5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,16,24),(4,1,17)]
theorem p5_B : baseOK p5_T p5_R p5_E = true := by decide +kernel
theorem p5_S0 : SliceN p5_R p5_T (0xcccccccccccccccccccccccccccccccc,4,[0, 2, 3, 4]) := mkSlice (w:=2) p5_B p6_B p6_L (by decide +kernel)
def p5_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0, 2, 3, 4])]
theorem p5_Y : ∀ s ∈ p5_Z, SliceN p5_R p5_T s := by
  unfold p5_Z
  simp only [List.forall_mem_cons]
  exact ⟨p5_S0,by simp⟩
noncomputable def p5_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p5_P : List (Nat × Nat) := [(16,17),(5,7),(4,7),(3,7),(2,7),(7,14),(6,15),(6,7)]
noncomputable def p5_K : List CutV := p5_C.map (mkCut p5_Z)
theorem p5_W : ∀ c ∈ p5_K, CutP p5_R p5_T c := cutsGood p5_Y (by decide +kernel)
theorem p5_Q : p5_P.all (sepOK p5_T) = true := by decide +kernel
def p5_D3 : List StD := []
theorem p5_I3 : LevelN p5_R p5_T 3 p5_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p5_D4 : List StD := [
mkSt [w2,w6,w0,w1,w3] 0x1c1814100c08040000000401]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p5_C4x0 : levelOK p5_T p5_K p5_P 3 (p5_D3.map Prod.fst) ((p5_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p5_I4 : LevelN p5_R p5_T 4 p5_D4 := levelStep p5_B p5_W p5_Q p5_I3 (chunks 64 p5_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p5_C4x0
  ))
theorem p5_L : LowN p5_R p5_T 5 := lowSearch p5_B p5_I4 (by decide +kernel)
def p4_T : Nat := 0xffffc888c000c000ffffc888c000c000
def p4_R : List Nat := [0, 1, 2, 3, 4, 5]
def p4_E : List (Nat × Nat × Nat) := [(0,34,35),(1,12,14),(2,10,14),(3,6,14),(4,32,48),(5,3,35)]
theorem p4_B : baseOK p4_T p4_R p4_E = true := by decide +kernel
theorem p4_S0 : SliceN p4_R p4_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4, 5]) := mkSlice (w:=1) p4_B p5_B p5_L (by decide +kernel)
def p4_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4, 5])]
theorem p4_Y : ∀ s ∈ p4_Z, SliceN p4_R p4_T s := by
  unfold p4_Z
  simp only [List.forall_mem_cons]
  exact ⟨p4_S0,by simp⟩
noncomputable def p4_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p4_P : List (Nat × Nat) := [(12,14),(13,14),(12,15),(10,14),(11,14),(10,15),(6,14),(7,14),(6,15),(34,35),(33,48),(32,48),(16,48),(2,35),(33,35),(14,28)]
noncomputable def p4_K : List CutV := p4_C.map (mkCut p4_Z)
theorem p4_W : ∀ c ∈ p4_K, CutP p4_R p4_T c := cutsGood p4_Y (by decide +kernel)
theorem p4_Q : p4_P.all (sepOK p4_T) = true := by decide +kernel
def p4_D4 : List StD := []
theorem p4_I4 : LevelN p4_R p4_T 4 p4_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p4_D5 : List StD := [
mkSt [w2,w6,w0,w1,w3,w5] 0x3c3834302c2824201c1814100c08040000000801]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p4_C5x0 : levelOK p4_T p4_K p4_P 4 (p4_D4.map Prod.fst) ((p4_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p4_I5 : LevelN p4_R p4_T 5 p4_D5 := levelStep p4_B p4_W p4_Q p4_I4 (chunks 64 p4_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p4_C5x0
  ))
theorem p4_L : LowN p4_R p4_T 6 := lowSearch p4_B p4_I5 (by decide +kernel)
def p8_T : Nat := 0xffa0c080ffa0c080ffa0c080ffa0c080
def p8_R : List Nat := [0, 1, 2, 3, 4]
def p8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,5,21)]
theorem p8_B : baseOK p8_T p8_R p8_E = true := by decide +kernel
def p8_Z : List SliceD := []
theorem p8_Y : ∀ s ∈ p8_Z, SliceN p8_R p8_T s := by intro s h; cases h
noncomputable def p8_C : List (Nat × List (Nat × Nat × Nat)) := []
def p8_P : List (Nat × Nat) := [(12,14),(5,7),(10,14),(3,7),(6,7),(17,24),(6,14),(5,21),(4,21),(17,21),(10,24),(13,21)]
noncomputable def p8_K : List CutV := p8_C.map (mkCut p8_Z)
theorem p8_W : ∀ c ∈ p8_K, CutP p8_R p8_T c := cutsGood p8_Y (by decide +kernel)
theorem p8_Q : p8_P.all (sepOK p8_T) = true := by decide +kernel
def p8_D3 : List StD := []
theorem p8_I3 : LevelN p8_R p8_T 3 p8_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p8_D4 : List StD := [
mkSt [w2,w6,w0,w1,w3] 0x32a2dea5a1c2c2824200c041814101c000900600]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p8_C4x0 : levelOK p8_T p8_K p8_P 3 (p8_D3.map Prod.fst) ((p8_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p8_I4 : LevelN p8_R p8_T 4 p8_D4 := levelStep p8_B p8_W p8_Q p8_I3 (chunks 64 p8_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p8_C4x0
  ))
theorem p8_L : LowN p8_R p8_T 5 := lowSearch p8_B p8_I4 (by decide +kernel)
def p7_T : Nat := 0xffffeeaaf000e000ffffeeaaf000e000
def p7_R : List Nat := [0, 1, 2, 3, 4, 5]
def p7_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,12,28),(5,1,33)]
theorem p7_B : baseOK p7_T p7_R p7_E = true := by decide +kernel
theorem p7_S0 : SliceN p7_R p7_T (0x55555555555555555555555555555555,5,[1, 2, 3, 4, 5]) := mkSlice (w:=0) p7_B p8_B p8_L (by decide +kernel)
def p7_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1, 2, 3, 4, 5])]
theorem p7_Y : ∀ s ∈ p7_Z, SliceN p7_R p7_T s := by
  unfold p7_Z
  simp only [List.forall_mem_cons]
  exact ⟨p7_S0,by simp⟩
noncomputable def p7_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p7_P : List (Nat × Nat) := [(12,13),(33,34),(12,14),(10,14),(8,13),(6,14),(4,13)]
noncomputable def p7_K : List CutV := p7_C.map (mkCut p7_Z)
theorem p7_W : ∀ c ∈ p7_K, CutP p7_R p7_T c := cutsGood p7_Y (by decide +kernel)
theorem p7_Q : p7_P.all (sepOK p7_T) = true := by decide +kernel
def p7_D4 : List StD := []
theorem p7_I4 : LevelN p7_R p7_T 4 p7_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p7_D5 : List StD := [
mkSt [w2,w6,w0,w1,w3,w5] 0x1814100c08040000000381]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p7_C5x0 : levelOK p7_T p7_K p7_P 4 (p7_D4.map Prod.fst) ((p7_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p7_I5 : LevelN p7_R p7_T 5 p7_D5 := levelStep p7_B p7_W p7_Q p7_I4 (chunks 64 p7_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p7_C5x0
  ))
theorem p7_L : LowN p7_R p7_T 6 := lowSearch p7_B p7_I5 (by decide +kernel)
def p10_T : Nat := 0xfc88fc88fc88fc88fc88fc88fc88fc88
def p10_R : List Nat := [0, 1, 2, 3]
def p10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,2,10)]
theorem p10_B : baseOK p10_T p10_R p10_E = true := by decide +kernel
def p10_Z : List SliceD := []
theorem p10_Y : ∀ s ∈ p10_Z, SliceN p10_R p10_T s := by intro s h; cases h
noncomputable def p10_C : List (Nat × List (Nat × Nat × Nat)) := []
def p10_P : List (Nat × Nat) := [(8,10),(1,3),(2,3),(3,6),(2,7),(5,12),(2,10),(3,5),(1,7),(6,10),(0,12)]
noncomputable def p10_K : List CutV := p10_C.map (mkCut p10_Z)
theorem p10_W : ∀ c ∈ p10_K, CutP p10_R p10_T c := cutsGood p10_Y (by decide +kernel)
theorem p10_Q : p10_P.all (sepOK p10_T) = true := by decide +kernel
def p10_D2 : List StD := []
theorem p10_I2 : LevelN p10_R p10_T 2 p10_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p10_D3 : List StD := [
mkSt [w2,w6,w0,w1] 0x2c29a40282010241c18140c08040100580]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p10_C3x0 : levelOK p10_T p10_K p10_P 2 (p10_D2.map Prod.fst) ((p10_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p10_I3 : LevelN p10_R p10_T 3 p10_D3 := levelStep p10_B p10_W p10_Q p10_I2 (chunks 64 p10_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p10_C3x0
  ))
theorem p10_L : LowN p10_R p10_T 4 := lowSearch p10_B p10_I3 (by decide +kernel)
def p9_T : Nat := 0xfffac0c0fffac0c0fffac0c0fffac0c0
def p9_R : List Nat := [0, 1, 2, 3, 4]
def p9_E : List (Nat × Nat × Nat) := [(0,16,17),(1,4,6),(2,2,6),(3,16,24),(4,1,17)]
theorem p9_B : baseOK p9_T p9_R p9_E = true := by decide +kernel
theorem p9_S0 : SliceN p9_R p9_T (0x55555555555555555555555555555555,4,[1, 2, 3, 4]) := mkSlice (w:=0) p9_B p10_B p10_L (by decide +kernel)
def p9_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1, 2, 3, 4])]
theorem p9_Y : ∀ s ∈ p9_Z, SliceN p9_R p9_T s := by
  unfold p9_Z
  simp only [List.forall_mem_cons]
  exact ⟨p9_S0,by simp⟩
noncomputable def p9_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p9_P : List (Nat × Nat) := [(4,6),(5,6),(4,7),(2,6),(3,6),(2,7),(16,17)]
noncomputable def p9_K : List CutV := p9_C.map (mkCut p9_Z)
theorem p9_W : ∀ c ∈ p9_K, CutP p9_R p9_T c := cutsGood p9_Y (by decide +kernel)
theorem p9_Q : p9_P.all (sepOK p9_T) = true := by decide +kernel
def p9_D3 : List StD := []
theorem p9_I3 : LevelN p9_R p9_T 3 p9_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p9_D4 : List StD := [
mkSt [w2,w6,w0,w1,w3] 0x1814100c08040000000381]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p9_C4x0 : levelOK p9_T p9_K p9_P 3 (p9_D3.map Prod.fst) ((p9_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p9_I4 : LevelN p9_R p9_T 4 p9_D4 := levelStep p9_B p9_W p9_Q p9_I3 (chunks 64 p9_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p9_C4x0
  ))
theorem p9_L : LowN p9_R p9_T 5 := lowSearch p9_B p9_I4 (by decide +kernel)
def p11_T : Nat := 0xeeaae000eeaae000eeaae000eeaae000
def p11_R : List Nat := [0, 1, 2, 3, 4]
def p11_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,1,17)]
theorem p11_B : baseOK p11_T p11_R p11_E = true := by decide +kernel
def p11_Z : List SliceD := []
theorem p11_Y : ∀ s ∈ p11_Z, SliceN p11_R p11_T s := by intro s h; cases h
noncomputable def p11_C : List (Nat × List (Nat × Nat × Nat)) := []
def p11_P : List (Nat × Nat) := [(12,13),(17,18),(12,14),(10,14),(8,13),(6,14),(4,13),(1,17),(0,17),(9,13),(5,13),(3,17),(18,26),(5,17)]
noncomputable def p11_K : List CutV := p11_C.map (mkCut p11_Z)
theorem p11_W : ∀ c ∈ p11_K, CutP p11_R p11_T c := cutsGood p11_Y (by decide +kernel)
theorem p11_Q : p11_P.all (sepOK p11_T) = true := by decide +kernel
def p11_D3 : List StD := []
theorem p11_I3 : LevelN p11_R p11_T 3 p11_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p11_D4 : List StD := [
mkSt [w2,w6,w0,w1,w3] 0x37b72ea6dd834302c2824201810041c0c08001500700]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p11_C4x0 : levelOK p11_T p11_K p11_P 3 (p11_D3.map Prod.fst) ((p11_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p11_I4 : LevelN p11_R p11_T 4 p11_D4 := levelStep p11_B p11_W p11_Q p11_I3 (chunks 64 p11_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p11_C4x0
  ))
theorem p11_L : LowN p11_R p11_T 5 := lowSearch p11_B p11_I4 (by decide +kernel)
def p13_T : Nat := 0xffc8c0c0ffc8c0c0ffc8c0c0ffc8c0c0
def p13_R : List Nat := [0, 1, 2, 3, 4]
def p13_E : List (Nat × Nat × Nat) := [(0,18,19),(1,4,6),(2,2,6),(3,16,24),(4,3,19)]
theorem p13_B : baseOK p13_T p13_R p13_E = true := by decide +kernel
def p13_Z : List SliceD := []
theorem p13_Y : ∀ s ∈ p13_Z, SliceN p13_R p13_T s := by intro s h; cases h
noncomputable def p13_C : List (Nat × List (Nat × Nat × Nat)) := []
def p13_P : List (Nat × Nat) := [(4,6),(5,6),(4,7),(2,6),(3,6),(2,7),(18,19),(17,24),(16,24),(8,24),(2,19),(17,19),(6,12),(6,10),(6,18),(3,19)]
noncomputable def p13_K : List CutV := p13_C.map (mkCut p13_Z)
theorem p13_W : ∀ c ∈ p13_K, CutP p13_R p13_T c := cutsGood p13_Y (by decide +kernel)
theorem p13_Q : p13_P.all (sepOK p13_T) = true := by decide +kernel
def p13_D3 : List StD := []
theorem p13_I3 : LevelN p13_R p13_T 3 p13_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p13_D4 : List StD := [
mkSt [w2,w6,w0,w1,w3] 0x83dcc6b20a4303c3834302c281c14100804180c24200140800]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p13_C4x0 : levelOK p13_T p13_K p13_P 3 (p13_D3.map Prod.fst) ((p13_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p13_I4 : LevelN p13_R p13_T 4 p13_D4 := levelStep p13_B p13_W p13_Q p13_I3 (chunks 64 p13_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p13_C4x0
  ))
theorem p13_L : LowN p13_R p13_T 5 := lowSearch p13_B p13_I4 (by decide +kernel)
def p14_T : Nat := 0xff88a080ff88a080ff88a080ff88a080
def p14_R : List Nat := [0, 1, 2, 3, 4]
def p14_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
theorem p14_B : baseOK p14_T p14_R p14_E = true := by decide +kernel
def p14_Z : List SliceD := []
theorem p14_Y : ∀ s ∈ p14_Z, SliceN p14_R p14_T s := by intro s h; cases h
noncomputable def p14_C : List (Nat × List (Nat × Nat × Nat)) := []
def p14_P : List (Nat × Nat) := [(12,13),(5,7),(4,7),(18,19),(9,13),(1,7),(18,24),(5,13),(3,19),(1,19),(3,7),(12,24),(11,19)]
noncomputable def p14_K : List CutV := p14_C.map (mkCut p14_Z)
theorem p14_W : ∀ c ∈ p14_K, CutP p14_R p14_T c := cutsGood p14_Y (by decide +kernel)
theorem p14_Q : p14_P.all (sepOK p14_T) = true := by decide +kernel
def p14_D3 : List StD := []
theorem p14_I3 : LevelN p14_R p14_T 3 p14_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p14_D4 : List StD := [
mkSt [w2,w6,w0,w1,w3] 0x372e9ae2220302c2824140c081c180420100100680]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p14_C4x0 : levelOK p14_T p14_K p14_P 3 (p14_D3.map Prod.fst) ((p14_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p14_I4 : LevelN p14_R p14_T 4 p14_D4 := levelStep p14_B p14_W p14_Q p14_I3 (chunks 64 p14_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p14_C4x0
  ))
theorem p14_L : LowN p14_R p14_T 5 := lowSearch p14_B p14_I4 (by decide +kernel)
def p15_T : Nat := 0xffeee0e0ffeee0e0ffeee0e0ffeee0e0
def p15_R : List Nat := [0, 1, 2, 3, 4]
def p15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,16,24),(4,1,17)]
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
mkSt [w2,w6,w0,w1,w3] 0x81]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p15_C4x0 : levelOK p15_T p15_K p15_P 3 (p15_D3.map Prod.fst) ((p15_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p15_I4 : LevelN p15_R p15_T 4 p15_D4 := levelStep p15_B p15_W p15_Q p15_I3 (chunks 64 p15_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p15_C4x0
  ))
theorem p15_L : LowN p15_R p15_T 5 := lowSearch p15_B p15_I4 (by decide +kernel)
def p16_T : Nat := 0xf8a8f8a8f8a8f8a8f8a8f8a8f8a8f8a8
def p16_R : List Nat := [0, 1, 2, 3]
def p16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12)]
theorem p16_B : baseOK p16_T p16_R p16_E = true := by decide +kernel
def p16_Z : List SliceD := []
theorem p16_Y : ∀ s ∈ p16_Z, SliceN p16_R p16_T s := by intro s h; cases h
noncomputable def p16_C : List (Nat × List (Nat × Nat × Nat)) := []
def p16_P : List (Nat × Nat) := [(4,5),(1,3),(0,3),(2,3),(3,10),(2,11),(10,12),(1,5),(3,9),(1,11),(5,9),(0,12)]
noncomputable def p16_K : List CutV := p16_C.map (mkCut p16_Z)
theorem p16_W : ∀ c ∈ p16_K, CutP p16_R p16_T c := cutsGood p16_Y (by decide +kernel)
theorem p16_Q : p16_P.all (sepOK p16_T) = true := by decide +kernel
def p16_D2 : List StD := []
theorem p16_I2 : LevelN p16_R p16_T 2 p16_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p16_D3 : List StD := [
mkSt [w2,w6,w0,w1] 0x32d6a642c24140c0828201c1810040100600]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p16_C3x0 : levelOK p16_T p16_K p16_P 2 (p16_D2.map Prod.fst) ((p16_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p16_I3 : LevelN p16_R p16_T 3 p16_D3 := levelStep p16_B p16_W p16_Q p16_I2 (chunks 64 p16_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p16_C3x0
  ))
theorem p16_L : LowN p16_R p16_T 4 := lowSearch p16_B p16_I3 (by decide +kernel)
def p19_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def p19_R : List Nat := [0, 1, 2]
def p19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem p19_B : baseOK p19_T p19_R p19_E = true := by decide +kernel
def p19_Z : List SliceD := []
theorem p19_Y : ∀ s ∈ p19_Z, SliceN p19_R p19_T s := by intro s h; cases h
noncomputable def p19_C : List (Nat × List (Nat × Nat × Nat)) := []
def p19_P : List (Nat × Nat) := [(4,6),(4,5),(1,3),(2,3),(2,6),(1,5)]
noncomputable def p19_K : List CutV := p19_C.map (mkCut p19_Z)
theorem p19_W : ∀ c ∈ p19_K, CutP p19_R p19_T c := cutsGood p19_Y (by decide +kernel)
theorem p19_Q : p19_P.all (sepOK p19_T) = true := by decide +kernel
def p19_D2 : List StD := []
theorem p19_I2 : LevelN p19_R p19_T 2 p19_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p19_D3 : List StD := [
mkSt [w2,w6,w0] 0x6c014100c080400c0300]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p19_C3x0 : levelOK p19_T p19_K p19_P 2 (p19_D2.map Prod.fst) ((p19_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p19_I3 : LevelN p19_R p19_T 3 p19_D3 := levelStep p19_B p19_W p19_Q p19_I2 (chunks 64 p19_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p19_C3x0
  ))
theorem p19_L : LowN p19_R p19_T 4 := lowSearch p19_B p19_I3 (by decide +kernel)
def p18_T : Nat := 0xe800e800e800e800e800e800e800e800
def p18_R : List Nat := [0, 1, 2, 3]
def p18_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,3,11)]
theorem p18_B : baseOK p18_T p18_R p18_E = true := by decide +kernel
theorem p18_S0 : SliceN p18_R p18_T (0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0, 1, 2]) := mkSlice (w:=8) p18_B p19_B p19_L (by decide +kernel)
def p18_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0, 1, 2])]
theorem p18_Y : ∀ s ∈ p18_Z, SliceN p18_R p18_T s := by
  unfold p18_Z
  simp only [List.forall_mem_cons]
  exact ⟨p18_S0,by simp⟩
noncomputable def p18_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p18_P : List (Nat × Nat) := [(12,14),(12,13),(9,11),(10,11),(10,14),(9,13),(6,14)]
noncomputable def p18_K : List CutV := p18_C.map (mkCut p18_Z)
theorem p18_W : ∀ c ∈ p18_K, CutP p18_R p18_T c := cutsGood p18_Y (by decide +kernel)
theorem p18_Q : p18_P.all (sepOK p18_T) = true := by decide +kernel
def p18_D3 : List StD := []
theorem p18_I3 : LevelN p18_R p18_T 3 p18_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p18_D4 : List StD := [
mkSt [w2,w6,w0,w1] 0x1814100c08040000000381]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p18_C4x0 : levelOK p18_T p18_K p18_P 3 (p18_D3.map Prod.fst) ((p18_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p18_I4 : LevelN p18_R p18_T 4 p18_D4 := levelStep p18_B p18_W p18_Q p18_I3 (chunks 64 p18_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p18_C4x0
  ))
theorem p18_L : LowN p18_R p18_T 5 := lowSearch p18_B p18_I4 (by decide +kernel)
def p17_T : Nat := 0xf8e8f800f8e8f800f8e8f800f8e8f800
def p17_R : List Nat := [0, 1, 2, 3, 4]
def p17_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,3,19)]
theorem p17_B : baseOK p17_T p17_R p17_E = true := by decide +kernel
theorem p17_S0 : SliceN p17_R p17_T (0xff00ff00ff00ff00ff00ff00ff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) p17_B p18_B p18_L (by decide +kernel)
def p17_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0, 1, 2, 4])]
theorem p17_Y : ∀ s ∈ p17_Z, SliceN p17_R p17_T s := by
  unfold p17_Z
  simp only [List.forall_mem_cons]
  exact ⟨p17_S0,by simp⟩
noncomputable def p17_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p17_P : List (Nat × Nat) := [(20,22),(20,21),(9,11),(10,11),(8,12),(9,13),(4,12),(3,11),(6,22),(3,19),(10,14),(5,21),(17,21)]
noncomputable def p17_K : List CutV := p17_C.map (mkCut p17_Z)
theorem p17_W : ∀ c ∈ p17_K, CutP p17_R p17_T c := cutsGood p17_Y (by decide +kernel)
theorem p17_Q : p17_P.all (sepOK p17_T) = true := by decide +kernel
def p17_D4 : List StD := []
theorem p17_I4 : LevelN p17_R p17_T 4 p17_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p17_D5 : List StD := [
mkSt [w2,w6,w0,w1,w3] 0x302c2824201c1814100c08040000000681]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p17_C5x0 : levelOK p17_T p17_K p17_P 4 (p17_D4.map Prod.fst) ((p17_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p17_I5 : LevelN p17_R p17_T 5 p17_D5 := levelStep p17_B p17_W p17_Q p17_I4 (chunks 64 p17_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p17_C5x0
  ))
theorem p17_L : LowN p17_R p17_T 6 := lowSearch p17_B p17_I5 (by decide +kernel)
def p21_T : Nat := 0xffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8
def p21_R : List Nat := [0, 1, 2, 3]
def p21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem p21_B : baseOK p21_T p21_R p21_E = true := by decide +kernel
theorem p21_S0 : SliceN p21_R p21_T (0xff00ff00ff00ff00ff00ff00ff00ff,4,[0, 1, 2]) := mkSlice (w:=0) p21_B p19_B p19_L (by decide +kernel)
def p21_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0, 1, 2])]
theorem p21_Y : ∀ s ∈ p21_Z, SliceN p21_R p21_T s := by
  unfold p21_Z
  simp only [List.forall_mem_cons]
  exact ⟨p21_S0,by simp⟩
noncomputable def p21_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p21_P : List (Nat × Nat) := [(4,6),(4,5),(1,3),(2,3),(2,6),(1,5),(0,8),(1,9)]
noncomputable def p21_K : List CutV := p21_C.map (mkCut p21_Z)
theorem p21_W : ∀ c ∈ p21_K, CutP p21_R p21_T c := cutsGood p21_Y (by decide +kernel)
theorem p21_Q : p21_P.all (sepOK p21_T) = true := by decide +kernel
def p21_D3 : List StD := []
theorem p21_I3 : LevelN p21_R p21_T 3 p21_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p21_D4 : List StD := [
mkSt [w2,w6,w0,w1] 0x1c1814100c08040000000401]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p21_C4x0 : levelOK p21_T p21_K p21_P 3 (p21_D3.map Prod.fst) ((p21_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p21_I4 : LevelN p21_R p21_T 4 p21_D4 := levelStep p21_B p21_W p21_Q p21_I3 (chunks 64 p21_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p21_C4x0
  ))
theorem p21_L : LowN p21_R p21_T 5 := lowSearch p21_B p21_I4 (by decide +kernel)
def p20_T : Nat := 0xfffff8e8fffff8e8fffff8e8fffff8e8
def p20_R : List Nat := [0, 1, 2, 3, 4]
def p20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,0,16)]
theorem p20_B : baseOK p20_T p20_R p20_E = true := by decide +kernel
theorem p20_S0 : SliceN p20_R p20_T (0xff00ff00ff00ff00ff00ff00ff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) p20_B p21_B p21_L (by decide +kernel)
def p20_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0, 1, 2, 4])]
theorem p20_Y : ∀ s ∈ p20_Z, SliceN p20_R p20_T s := by
  unfold p20_Z
  simp only [List.forall_mem_cons]
  exact ⟨p20_S0,by simp⟩
noncomputable def p20_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p20_P : List (Nat × Nat) := [(4,6),(4,5),(1,3),(2,3),(2,6),(1,5),(4,12)]
noncomputable def p20_K : List CutV := p20_C.map (mkCut p20_Z)
theorem p20_W : ∀ c ∈ p20_K, CutP p20_R p20_T c := cutsGood p20_Y (by decide +kernel)
theorem p20_Q : p20_P.all (sepOK p20_T) = true := by decide +kernel
def p20_D4 : List StD := []
theorem p20_I4 : LevelN p20_R p20_T 4 p20_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p20_D5 : List StD := [
mkSt [w2,w6,w0,w1,w3] 0x1814100c08040000000381]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p20_C5x0 : levelOK p20_T p20_K p20_P 4 (p20_D4.map Prod.fst) ((p20_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p20_I5 : LevelN p20_R p20_T 5 p20_D5 := levelStep p20_B p20_W p20_Q p20_I4 (chunks 64 p20_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p20_C5x0
  ))
theorem p20_L : LowN p20_R p20_T 6 := lowSearch p20_B p20_I5 (by decide +kernel)
def p22_T : Nat := 0xffe80000ffe80000ffe80000ffe80000
def p22_R : List Nat := [0, 1, 2, 3, 4]
def p22_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,17,21),(3,16,24),(4,3,19)]
theorem p22_B : baseOK p22_T p22_R p22_E = true := by decide +kernel
theorem p22_S0 : SliceN p22_R p22_T (0xff00ff00ff00ff00ff00ff00ff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) p22_B p18_B p18_L (by decide +kernel)
def p22_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0, 1, 2, 4])]
theorem p22_Y : ∀ s ∈ p22_Z, SliceN p22_R p22_T s := by
  unfold p22_Z
  simp only [List.forall_mem_cons]
  exact ⟨p22_S0,by simp⟩
noncomputable def p22_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p22_P : List (Nat × Nat) := [(20,22),(20,21),(17,19),(18,19),(18,22),(17,21),(16,24),(17,25)]
noncomputable def p22_K : List CutV := p22_C.map (mkCut p22_Z)
theorem p22_W : ∀ c ∈ p22_K, CutP p22_R p22_T c := cutsGood p22_Y (by decide +kernel)
theorem p22_Q : p22_P.all (sepOK p22_T) = true := by decide +kernel
def p22_D4 : List StD := []
theorem p22_I4 : LevelN p22_R p22_T 4 p22_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p22_D5 : List StD := [
mkSt [w2,w6,w0,w1,w3] 0x1c1814100c08040000000401]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p22_C5x0 : levelOK p22_T p22_K p22_P 4 (p22_D4.map Prod.fst) ((p22_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p22_I5 : LevelN p22_R p22_T 5 p22_D5 := levelStep p22_B p22_W p22_Q p22_I4 (chunks 64 p22_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p22_C5x0
  ))
theorem p22_L : LowN p22_R p22_T 6 := lowSearch p22_B p22_I5 (by decide +kernel)
def p23_T : Nat := 0xfff8faf8fff8faf8fff8faf8fff8faf8
def p23_R : List Nat := [0, 1, 2, 3, 4]
def p23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,8,24)]
theorem p23_B : baseOK p23_T p23_R p23_E = true := by decide +kernel
def p23_Z : List SliceD := []
theorem p23_Y : ∀ s ∈ p23_Z, SliceN p23_R p23_T s := by intro s h; cases h
noncomputable def p23_C : List (Nat × List (Nat × Nat × Nat)) := []
def p23_P : List (Nat × Nat) := [(8,9),(1,3),(0,3),(1,4),(0,4),(2,3),(3,18),(2,19),(2,4),(18,24),(1,9),(3,17),(1,19),(4,8),(4,16),(0,20),(9,17),(0,24)]
noncomputable def p23_K : List CutV := p23_C.map (mkCut p23_Z)
theorem p23_W : ∀ c ∈ p23_K, CutP p23_R p23_T c := cutsGood p23_Y (by decide +kernel)
theorem p23_Q : p23_P.all (sepOK p23_T) = true := by decide +kernel
def p23_D3 : List StD := []
theorem p23_I3 : LevelN p23_R p23_T 3 p23_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p23_D4 : List StD := [
mkSt [w2,w6,w0,w1,w3] 0x9460f7358b52c443c343024201c140c0840382c182804100140900]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p23_C4x0 : levelOK p23_T p23_K p23_P 3 (p23_D3.map Prod.fst) ((p23_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p23_I4 : LevelN p23_R p23_T 4 p23_D4 := levelStep p23_B p23_W p23_Q p23_I3 (chunks 64 p23_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p23_C4x0
  ))
theorem p23_L : LowN p23_R p23_T 5 := lowSearch p23_B p23_I4 (by decide +kernel)
def p24_T : Nat := 0xf8e8f8e8f8e8f8e8f8e8f8e8f8e8f8e8
def p24_R : List Nat := [0, 1, 2, 3]
def p24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12)]
theorem p24_B : baseOK p24_T p24_R p24_E = true := by decide +kernel
theorem p24_S0 : SliceN p24_R p24_T (0xff00ff00ff00ff00ff00ff00ff00ff,4,[0, 1, 2]) := mkSlice (w:=0) p24_B p19_B p19_L (by decide +kernel)
def p24_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0, 1, 2])]
theorem p24_Y : ∀ s ∈ p24_Z, SliceN p24_R p24_T s := by
  unfold p24_Z
  simp only [List.forall_mem_cons]
  exact ⟨p24_S0,by simp⟩
noncomputable def p24_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p24_P : List (Nat × Nat) := [(4,6),(4,5),(1,3),(2,3),(2,6),(1,5),(4,12)]
noncomputable def p24_K : List CutV := p24_C.map (mkCut p24_Z)
theorem p24_W : ∀ c ∈ p24_K, CutP p24_R p24_T c := cutsGood p24_Y (by decide +kernel)
theorem p24_Q : p24_P.all (sepOK p24_T) = true := by decide +kernel
def p24_D3 : List StD := []
theorem p24_I3 : LevelN p24_R p24_T 3 p24_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p24_D4 : List StD := [
mkSt [w2,w6,w0,w1] 0x1814100c08040000000381]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p24_C4x0 : levelOK p24_T p24_K p24_P 3 (p24_D3.map Prod.fst) ((p24_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p24_I4 : LevelN p24_R p24_T 4 p24_D4 := levelStep p24_B p24_W p24_Q p24_I3 (chunks 64 p24_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p24_C4x0
  ))
theorem p24_L : LowN p24_R p24_T 5 := lowSearch p24_B p24_I4 (by decide +kernel)
def p12_T : Nat := 0xfffff8e8fa00f800fffff8e8fa00f800
def p12_R : List Nat := [0, 1, 2, 3, 4, 5]
def p12_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,9,25),(5,3,35)]
theorem p12_B : baseOK p12_T p12_R p12_E = true := by decide +kernel
theorem p12_S0 : SliceN p12_R p12_T (0x33333333333333333333333333333333,7,[0, 2, 3, 4, 5]) := mkSlice (w:=0) p12_B p3_B p3_L (by decide +kernel)
theorem p12_S1 : SliceN p12_R p12_T (0x55555555555555555555555555555555,5,[1, 2, 3, 4, 5]) := mkSlice (w:=0) p12_B p13_B p13_L (by decide +kernel)
theorem p12_S2 : SliceN p12_R p12_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0, 1, 3, 4, 5]) := mkSlice (w:=0) p12_B p14_B p14_L (by decide +kernel)
theorem p12_S3 : SliceN p12_R p12_T (0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4, 5]) := mkSlice (w:=2) p12_B p15_B p15_L (by decide +kernel)
theorem p12_S4 : SliceN p12_R p12_T (0xf000f000f000f000f000f000f000f00,4,[0, 1, 4, 5]) := mkSlice (w:=8) p12_B p16_B p16_L (by decide +kernel)
theorem p12_S5 : SliceN p12_R p12_T (0x44444444444444444444444444444444,4,[2, 3, 4, 5]) := mkSlice (w:=2) p12_B p6_B p6_L (by decide +kernel)
theorem p12_S6 : SliceN p12_R p12_T (0xffff0000ffff0000ffff0000ffff,6,[0, 1, 2, 3, 5]) := mkSlice (w:=0) p12_B p17_B p17_L (by decide +kernel)
theorem p12_S7 : SliceN p12_R p12_T (0xffffffff00000000ffffffff00000000,6,[0, 1, 2, 3, 4]) := mkSlice (w:=32) p12_B p20_B p20_L (by decide +kernel)
theorem p12_S8 : SliceN p12_R p12_T (0xff000000ff000000ff000000ff,5,[0, 1, 2, 5]) := mkSlice (w:=0) p12_B p18_B p18_L (by decide +kernel)
theorem p12_S9 : SliceN p12_R p12_T (0xff00ff0000000000ff00ff00000000,5,[0, 1, 2, 4]) := mkSlice (w:=32) p12_B p21_B p21_L (by decide +kernel)
theorem p12_S10 : SliceN p12_R p12_T (0xff00ff00ff00ff00ff00ff00ff00ff,6,[0, 1, 2, 4, 5]) := mkSlice (w:=0) p12_B p22_B p22_L (by decide +kernel)
theorem p12_S11 : SliceN p12_R p12_T (0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0, 1, 2, 4, 5]) := mkSlice (w:=8) p12_B p23_B p23_L (by decide +kernel)
theorem p12_S12 : SliceN p12_R p12_T (0xffff000000000000ffff00000000,5,[0, 1, 2, 3]) := mkSlice (w:=32) p12_B p24_B p24_L (by decide +kernel)
theorem p12_S13 : SliceN p12_R p12_T (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,4,[0, 3, 4, 5]) := mkSlice (w:=2) p12_B p6_B p6_L (by decide +kernel)
def p12_Z : List SliceD := [(0x33333333333333333333333333333333,7,[0, 2, 3, 4, 5]),(0x55555555555555555555555555555555,5,[1, 2, 3, 4, 5]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0, 1, 3, 4, 5]),(0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4, 5]),(0xf000f000f000f000f000f000f000f00,4,[0, 1, 4, 5]),(0x44444444444444444444444444444444,4,[2, 3, 4, 5]),(0xffff0000ffff0000ffff0000ffff,6,[0, 1, 2, 3, 5]),(0xffffffff00000000ffffffff00000000,6,[0, 1, 2, 3, 4]),(0xff000000ff000000ff000000ff,5,[0, 1, 2, 5]),(0xff00ff0000000000ff00ff00000000,5,[0, 1, 2, 4]),(0xff00ff00ff00ff00ff00ff00ff00ff,6,[0, 1, 2, 4, 5]),(0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0, 1, 2, 4, 5]),(0xffff000000000000ffff00000000,5,[0, 1, 2, 3]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,4,[0, 3, 4, 5])]
theorem p12_Y : ∀ s ∈ p12_Z, SliceN p12_R p12_T s := by
  unfold p12_Z
  simp only [List.forall_mem_cons]
  exact ⟨p12_S0,p12_S1,p12_S2,p12_S3,p12_S4,p12_S5,p12_S6,p12_S7,p12_S8,p12_S9,p12_S10,p12_S11,p12_S12,p12_S13,by simp⟩
noncomputable def p12_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2,dC 0x2010101,dC 0x3,dC 0x4,dC 0x5,dC 0x6,dC 0x6040202010101,dC 0x3010107,dC 0x7,dC 0x3010108,dC 0x2010201,dC 0x3010209,dC 0x301020a,dC 0x3010208,dC 0x6040202010201,dC 0x6040102010201,dC 0x6030102010201,dC 0x301020b,dC 0xb,dC 0x6030402010201,dC 0x3010207,dC 0xc,dC 0x301020d,dC 0x6040402010201,dC 0x6050302010201,dC 0x2010301,dC 0x301030b,dC 0x3010307,dC 0x3010308,dC 0x2010401,dC 0xe,dC 0x3010407,dC 0x3010408,dC 0x301040a,dC 0x3010201,dC 0x9,dC 0xa,dC 0x3010301,dC 0x4010308,dC 0x401020b,dC 0x5010208,dC 0x4010201,dC 0x402020401020b,dC 0x5020205010208,dC 0xd,dC 0x4010301,dC 0x6020204010301,dC 0x5010308,dC 0x5010101,dC 0x6030205010101,dC 0x8,dC 0x5010401,dC 0x501040b,dC 0x5010407,dC 0x5020208,dC 0x403020402020b,dC 0x5030205020208,dC 0x3020201,dC 0x6010203020301,dC 0x3020301,dC 0x4030308,dC 0x4020201,dC 0x403020b,dC 0x5030208,dC 0x6010204020301,dC 0x4020301,dC 0x5030308,dC 0x6010205020101,dC 0x5020101,dC 0x5020401,dC 0x503040b,dC 0x403030d,dC 0x5030407]
def p12_P : List (Nat × Nat) := [(9,11),(36,38),(36,37),(24,25),(10,11),(8,12),(9,12),(34,35),(10,14),(4,12),(3,11),(9,25),(34,50),(12,24),(5,35),(3,35),(1,25),(12,36),(25,41),(34,38),(24,28),(17,25),(24,56),(36,44),(9,13),(5,13),(5,37),(24,27),(33,48),(6,38),(32,48),(36,49),(33,35),(33,37),(33,49),(36,52),(41,44),(24,30),(34,56),(8,13),(5,12),(42,43),(26,27),(42,56),(6,14),(40,44),(4,13),(26,30),(20,28),(1,37)]
noncomputable def p12_K : List CutV := p12_C.map (mkCut p12_Z)
theorem p12_W : ∀ c ∈ p12_K, CutP p12_R p12_T c := cutsGood p12_Y (by decide +kernel)
theorem p12_Q : p12_P.all (sepOK p12_T) = true := by decide +kernel
def p12_D3 : List StD := []
theorem p12_I3 : LevelN p12_R p12_T 3 p12_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p12_D4 : List StD := [
mkSt [w2,w0,w1,w36,w150] 0x1e5a1d800005c840424140028080d00480]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p12_C4x0 : levelOK p12_T p12_K p12_P 3 (p12_D3.map Prod.fst) ((p12_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p12_I4 : LevelN p12_R p12_T 4 p12_D4 := levelStep p12_B p12_W p12_Q p12_I3 (chunks 64 p12_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p12_C4x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p12_D5 : List StD := [
mkSt [w283,w2,w0,w1,w3,w5] 0x107b9ac5a94a481000004844403834241c18303c2c28140c000540800,
mkSt [w0,w9,w1,w57,w36,w5] 0x14e534076b1355a927307458706804301824140c08283c0003108701,
mkSt [w6,w9,w1,w57,w50,w5] 0x10b521294129439ce03074302458046c180c283c0003108581,
mkSt [w22,w2,w0,w27,w3,w5] 0x1fdfb72df259d9985c688c243c101c1830005808282c0500780,
mkSt [w38,w22,w2,w0,w3,w5] 0x2e31edc2c02b21c08c305c5484082420102c040100600,
mkSt [w2,w0,w1,w3,w284,w5] 0x1fb71ee9e601c00088305c544c5024002c202804080d00700,
mkSt [w2,w9,w1,w36,w50,w5] 0x1694894059b865a92838343c6004240c50182808580003108601,
mkSt [w38,w2,w0,w3,w36,w5] 0x372dea80002621c004582c505c5484003c2414080d00680,
mkSt [w2,w0,w1,w36,w149,w5] 0xa92f5885a92831cc6305c98681404241008303c00280c03d08681,
mkSt [w2,w0,w285,w1,w3,w5] 0x16b720586b1a85a928385484343c7024006008305828041404108701,
mkSt [w2,w6,w0,w1,w3,w150] 0x26e6a601001dddc05c848c240814282c0c000500580,
mkSt [w151,w2,w0,w1,w36,w5] 0x229e61c000261d805c3c0028506804240c0900500,
mkSt [w92,w2,w0,w1,w36,w5] 0x26a7efea72ea62d884242810605804ac14081c303c005100780]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p12_C5x0 : levelOK p12_T p12_K p12_P 4 (p12_D4.map Prod.fst) ((p12_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p12_I5 : LevelN p12_R p12_T 5 p12_D5 := levelStep p12_B p12_W p12_Q p12_I4 (chunks 64 p12_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p12_C5x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p12_D6 : List StD := [
mkSt [w2,w152,w0,w1,w3,w5] 0x209111f427c9cfa73ec54b15c2c5c54504c28201c18100058043c30142c0c2401000c00550903,
mkSt [w2,w6,w0,w1,w3,w91,w5] 0xe38034c30b28a2c00000000c82021c88585c544c50241c1800040c3c281401c01910702,
mkSt [w2,w6,w0,w1,w91,w5] 0xe24221ee0dec101010118949896d285c54504c28201c18100004583c302c140c2401c00c00401958904,
mkSt [w286,w2,w6,w0,w1,w3,w5] 0x2eae7a62e21ddf5f2ea61c50183c305c4c041c08242c14000d00700,
mkSt [w6,w0,w9,w1,w3,w57,w5] 0x89c81c59e70920869828c51040a01240743040583c0824146c0418602c0c28680003148881,
mkSt [w93,w6,w0,w9,w1,w3,w5] 0x85369cf28a6087a1c86b16a4a054687c14786c3c2c241060000c08183028580403140981,
mkSt [w153,w6,w0,w9,w1,w3,w5] 0xaa22a24e091a8069e0a7029a3058a002438505c8c143010043c2c1c840818800c24008803401550882,
mkSt [w96,w6,w0,w9,w1,w3,w5] 0xa24a94a1633c3b42282b072ca24560708c281410582c2490045c0c0818003003403910782,
mkSt [w22,w2,w0,w9,w1,w3,w5] 0x4310c419ee7b5885a92741c04bc848c203c241018300028080460582c02d08781,
mkSt [w22,w2,w0,w1,w3,w5] 0x5269208a051e49c6d16db6c5c54944c6c6000688c3c242c0830045810282001148981,
mkSt [w2,w0,w9,w1,w3,w36,w5] 0xa10f10138b0490cd0a908c2ea0039c282c5484143c0430240c08185828600001803110782,
mkSt [w2,w6,w9,w1,w3,w50,w5] 0x60480459e60d30c38e70e698594490382c548c943c607c240c0050180828580403148801,
mkSt [w95,w2,w6,w9,w1,w3,w5] 0x84f81ce97a6307adc96b08a4a0943c300c848c24140018502808602c580403140881,
mkSt [w2,w6,w0,w27,w9,w3,w5] 0xb182c80b013c70d1e305850c1c60b141840705c848c4c3c301c24180028040858602c01404550802,
mkSt [w38,w2,w6,w0,w9,w3,w5] 0xd1c348901e3a6c5143868c162849000103c70848c143c300c18005c542808046058242c05004950882,
mkSt [w38,w2,w6,w0,w3,w5] 0x52899b8db52231b79c61b6068502030105c5404288c3c88842c1408000c582405148a01,
mkSt [w2,w6,w0,w1,w3,w149,w5] 0xb75f0d692ae5b14e5a800010307b01dbb70c0305868148c24100c003c28082c0405c05803001003d18705,
mkSt [w287,w2,w6,w0,w1,w3,w5] 0x2aa35f6b2ed998aea61c188430043c2c246008005854500c01006100682,
mkSt [w2,w6,w0,w288,w1,w3,w5] 0x22e32ae6a6420001ddddc03c5c8c842c082414300c000500600,
mkSt [w289,w2,w6,w0,w1,w3,w5] 0x3340cb982e1470524247092c4880e0e3000a05c8c14080458304c1c0c24002c03405801006518684,
mkSt [w2,w6,w0,w1,w3,w290,w5] 0x3f83672eaa59d249a1021c3c885c404c14240800680c2c04502801900781,
mkSt [w2,w6,w0,w291,w1,w3,w5] 0x22e322e6a6420001ddddc0585c8c4c2c082414300c000500600,
mkSt [w12,w6,w0,w1,w3,w57,w5] 0x4180621ee6b50c3140312ca83987440681458100c702860002c04503c2401940801,
mkSt [w12,w96,w6,w0,w1,w3,w5] 0x41d06492781cf1839a76412839850582c085c4c680c102818001c143c30240540900,
mkSt [w2,w6,w0,w1,w3,w292,w5] 0x37432e8de48da49a2221c0585c28548c1c5000600468240c07d00681,
mkSt [w2,w293,w6,w0,w1,w3,w5] 0x3b401ec1e2a802c028002806600718185c8c04308480141c24182c000c08801510682,
mkSt [w16,w2,w6,w1,w3,w50,w5] 0x320079dd0328ec6b4e312d47314585c54103c148c5034240408000c742807d40801,
mkSt [w2,w0,w1,w57,w36,w5] 0x45db0b2c2b15614860f610374e87458ac6830000c243c600428140b40b00240180ad18685,
mkSt [w2,w6,w0,w1,w57,w50,w5] 0x320b6210f7350739ce762d2829c7468148c582c7008280034500c3c240400540801,
mkSt [w151,w2,w6,w0,w1,w3,w5] 0x2b2aea5d5dc0001eea61c05c3c2c285000688c24040c0900600,
mkSt [w2,w6,w0,w294,w1,w3,w5] 0xc30b3092ca2480200000000a70671c605854688c240800040c303c280180bd10602,
mkSt [w2,w6,w0,w295,w1,w3,w5] 0x23232eb2ea420001ddddc0688c24142c085828300c000500600,
mkSt [w2,w6,w0,w296,w3,w5] 0x2422a09e9c9e8101010118d2d69490c745c544c5020a42860100004582c30240c140c800401401958904,
mkSt [w2,w6,w0,w297,w1,w3,w5] 0x236322b2ea420001ddddc05c688c24142c083c28300c000500680,
mkSt [w2,w0,w1,w36,w50,w5] 0x5d9b296e894f41ca757684a4108ac683c10000850305828040c240b40e402407c0e118685,
mkSt [w298,w2,w6,w0,w1,w3,w5] 0x2aeb6b5f1deea61eea61d88430588c241404083c28602c0100680,
mkSt [w2,w133,w6,w0,w1,w3,w5] 0xb19af84f9d000000e3058dd00060b13a60060688c64243c30b80860000c281404582c05807c0ed50803,
mkSt [w92,w2,w6,w0,w1,w3,w5] 0x2aeb231c1deea61eea61d884588c245004083c282c600100600,
mkSt [w2,w299,w6,w0,w1,w3,w5] 0x2d8e83d40000ec5b9a062d490006850c0143c30240818000c0460582c2810407d40802,
mkSt [w2,w6,w0,w300,w1,w3,w5] 0xb30b30b28eb6a9c000000630b2882600688c3c3024080c6000140458282c07c11110702,
mkSt [w2,w301,w6,w0,w1,w3,w5] 0x2fef3b5eddf3b61f2f61d8448c283c30a41c6000082474142c0500780,
mkSt [w97,w2,w6,w0,w154,w3,w5] 0x29cf83dc8535ac61ce75a80941cc48c24040c5830b4801c5c68142c000811d40801,
mkSt [w2,w6,w0,w154,w3,w5] 0x5db85b8407d751c6d7512288c7420680c2c2860582414100008043011c12148802]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p12_C6x0 : levelOK p12_T p12_K p12_P 5 (p12_D5.map Prod.fst) ((p12_D6.drop (0*64)).take 64) = true := by decide +kernel
theorem p12_I6 : LevelN p12_R p12_T 6 p12_D6 := levelStep p12_B p12_W p12_Q p12_I5 (chunks 64 p12_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p12_C6x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p12_D7 : List StD := [
mkSt [w31,w2,w6,w0,w1,w3,w5] 0x380df5f1714dc2022ded64644de15c84400dd94014458545004100c1800600814642c6801801402400c02802000800520708,
mkSt [w2,w6,w0,w9,w1,w3,w5] 0xd99bc2d9c1a39b4280021ddd9d1d1ed841800d421c54688c843c2418003028080458602c04c02c03804801400c05400520788,
mkSt [w12,w2,w6,w0,w1,w3,w5] 0x40020f0703418008040201036130594c961b0982c074b0085854688c240408000c449c50143c2c2801802c00407407006c01406960808,
mkSt [w16,w2,w6,w0,w1,w3,w5] 0x380df5e9554dc202021d70102de94205554dc11d41858543c28600014049c8c2c240c7407c01402c00c00408408007920708,
mkSt [w2,w6,w0,w1,w140,w3,w5] 0x13a19b014140839f1c43499b06c146d59301414c48c74344c3020a43c2c28a0601000040c1409404c09008c00401558806,
mkSt [w141,w2,w6,w0,w1,w3,w5] 0x1782069d526368811db65810d136cb109a26102c341430043c882884800809409c09009800401518586,
mkSt [w2,w6,w0,w1,w3,w57,w5] 0x4219000242d5c6f853b8d6a884209108842c00c66b55021074682c20582860a80040503c240c04140b400c0a40900a80240a000560808,
mkSt [w93,w2,w6,w0,w1,w3,w5] 0x1d936ecd6e996364e52e868e0925ced189240c5854688c24040c2c083c283000600b40c000c0900b800518706,
mkSt [w153,w2,w6,w0,w1,w3,w5] 0x1f4efde7b71d3bb4e5432b0e08a76541a9140c2c748c283000040c3c0884582488800b400c0940c400518785,
mkSt [w96,w2,w6,w0,w1,w3,w5] 0xa118a3876318cea0d98d45631ac0cc0aa25a018c00688c2860305c4c3c040c24002c140b40d80940d400c0d00040cd20708,
mkSt [w2,w0,w1,w3,w36,w5] 0x55ca196c3bb5584b86f581b568058546850243c0028080c04600000b40dc09007c01918606,
mkSt [w2,w6,w0,w1,w145,w3,w5] 0x195d46c0c16a6764c0c0cf46e280ce9d58d640d00e828b4688c80b0203c0c2c1c642460005814083010040940040900e805958a85,
mkSt [w146,w2,w6,w0,w1,w3,w5] 0x31f5f115d118e5f924c8b5f10e286495d12200c88c430582c281400244c60688c08040c0580940f400409004c0f000d20708,
mkSt [w2,w6,w0,w1,w3,w50,w5] 0x2e12008618393601252422218d99b1ae142918242185468bc3c0c50008c2810580408240b41000f800402401400c0fd20708,
mkSt [w95,w2,w6,w0,w1,w3,w5] 0x1bd3e45f511cfc86cd6fc96e8ca5f11184344458302850008c142c682404080c0b410c00402401410800d18687,
mkSt [w2,w6,w302,w0,w1,w3,w5] 0x178b8389a18ae3a19ec18141414e8e9b9794d284814688c5c4c3c0c2c281400045824601008300b407c00401400c11558886,
mkSt [w97,w2,w6,w0,w1,w3,w5] 0xe118e14fa3188e609a874e631ac2840a61180e05c08c6828600430801c7414242c00080b412409411c0040cc01411920708]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p12_C7x0 : levelOK p12_T p12_K p12_P 6 (p12_D6.map Prod.fst) ((p12_D7.drop (0*64)).take 64) = true := by decide +kernel
theorem p12_I7 : LevelN p12_R p12_T 7 p12_D7 := levelStep p12_B p12_W p12_Q p12_I6 (chunks 64 p12_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p12_C7x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p12_D8 : List StD := [
mkSt [w2,w6,w0,w1,w3,w5] 0x11c8201e1c1a158b9b9794101a181785468502860043c8c2c0800305824140c0b40000940900cc02404d58807]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p12_C8x0 : levelOK p12_T p12_K p12_P 7 (p12_D7.map Prod.fst) ((p12_D8.drop (0*64)).take 64) = true := by decide +kernel
theorem p12_I8 : LevelN p12_R p12_T 8 p12_D8 := levelStep p12_B p12_W p12_Q p12_I7 (chunks 64 p12_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p12_C8x0
  ))
theorem p12_L : LowN p12_R p12_T 9 := lowSearch p12_B p12_I8 (by decide +kernel)
def p27_T : Nat := 0xf8c8f8c8f8c8f8c8f8c8f8c8f8c8f8c8
def p27_R : List Nat := [0, 1, 2, 3]
def p27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,4,12)]
theorem p27_B : baseOK p27_T p27_R p27_E = true := by decide +kernel
def p27_Z : List SliceD := []
theorem p27_Y : ∀ s ∈ p27_Z, SliceN p27_R p27_T s := by intro s h; cases h
noncomputable def p27_C : List (Nat × List (Nat × Nat × Nat)) := []
def p27_P : List (Nat × Nat) := [(4,6),(1,3),(2,3),(9,12),(2,6),(3,10),(2,11),(3,9),(1,11),(6,10),(0,12)]
noncomputable def p27_K : List CutV := p27_C.map (mkCut p27_Z)
theorem p27_W : ∀ c ∈ p27_K, CutP p27_R p27_T c := cutsGood p27_Y (by decide +kernel)
theorem p27_Q : p27_P.all (sepOK p27_T) = true := by decide +kernel
def p27_D2 : List StD := []
theorem p27_I2 : LevelN p27_R p27_T 2 p27_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p27_D3 : List StD := [
mkSt [w2,w6,w0,w1] 0x2e82540282018241c14100c08040100580]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p27_C3x0 : levelOK p27_T p27_K p27_P 2 (p27_D2.map Prod.fst) ((p27_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p27_I3 : LevelN p27_R p27_T 3 p27_D3 := levelStep p27_B p27_W p27_Q p27_I2 (chunks 64 p27_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p27_C3x0
  ))
theorem p27_L : LowN p27_R p27_T 4 := lowSearch p27_B p27_I3 (by decide +kernel)
def p26_T : Nat := 0xffeaf0e0ffeaf0e0ffeaf0e0ffeaf0e0
def p26_R : List Nat := [0, 1, 2, 3, 4]
def p26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,4,12),(4,1,17)]
theorem p26_B : baseOK p26_T p26_R p26_E = true := by decide +kernel
theorem p26_S0 : SliceN p26_R p26_T (0x55555555555555555555555555555555,4,[1, 2, 3, 4]) := mkSlice (w:=0) p26_B p27_B p27_L (by decide +kernel)
def p26_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1, 2, 3, 4])]
theorem p26_Y : ∀ s ∈ p26_Z, SliceN p26_R p26_T s := by
  unfold p26_Z
  simp only [List.forall_mem_cons]
  exact ⟨p26_S0,by simp⟩
noncomputable def p26_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p26_P : List (Nat × Nat) := [(4,5),(17,18),(4,6),(2,6),(0,5)]
noncomputable def p26_K : List CutV := p26_C.map (mkCut p26_Z)
theorem p26_W : ∀ c ∈ p26_K, CutP p26_R p26_T c := cutsGood p26_Y (by decide +kernel)
theorem p26_Q : p26_P.all (sepOK p26_T) = true := by decide +kernel
def p26_D3 : List StD := []
theorem p26_I3 : LevelN p26_R p26_T 3 p26_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p26_D4 : List StD := [
mkSt [w2,w6,w0,w1,w3] 0x100c08040000000281]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p26_C4x0 : levelOK p26_T p26_K p26_P 3 (p26_D3.map Prod.fst) ((p26_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p26_I4 : LevelN p26_R p26_T 4 p26_D4 := levelStep p26_B p26_W p26_Q p26_I3 (chunks 64 p26_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p26_C4x0
  ))
theorem p26_L : LowN p26_R p26_T 5 := lowSearch p26_B p26_I4 (by decide +kernel)
def p28_T : Nat := 0xeae0eae0eae0eae0eae0eae0eae0eae0
def p28_R : List Nat := [0, 1, 2, 3]
def p28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem p28_B : baseOK p28_T p28_R p28_E = true := by decide +kernel
def p28_Z : List SliceD := []
theorem p28_Y : ∀ s ∈ p28_Z, SliceN p28_R p28_T s := by intro s h; cases h
noncomputable def p28_C : List (Nat × List (Nat × Nat × Nat)) := []
def p28_P : List (Nat × Nat) := [(4,5),(9,10),(4,6),(2,6),(0,5),(1,9),(0,9),(1,5),(3,9),(6,10)]
noncomputable def p28_K : List CutV := p28_C.map (mkCut p28_Z)
theorem p28_W : ∀ c ∈ p28_K, CutP p28_R p28_T c := cutsGood p28_Y (by decide +kernel)
theorem p28_Q : p28_P.all (sepOK p28_T) = true := by decide +kernel
def p28_D2 : List StD := []
theorem p28_I2 : LevelN p28_R p28_T 2 p28_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p28_D3 : List StD := [
mkSt [w2,w6,w0,w1] 0x2a61d9424201c181004140c080100500]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p28_C3x0 : levelOK p28_T p28_K p28_P 2 (p28_D2.map Prod.fst) ((p28_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p28_I3 : LevelN p28_R p28_T 3 p28_D3 := levelStep p28_B p28_W p28_Q p28_I2 (chunks 64 p28_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p28_C3x0
  ))
theorem p28_L : LowN p28_R p28_T 4 := lowSearch p28_B p28_I3 (by decide +kernel)
def p29_T : Nat := 0xffc0e0c0ffc0e0c0ffc0e0c0ffc0e0c0
def p29_R : List Nat := [0, 1, 2, 3, 4]
def p29_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,5,13),(4,8,24)]
theorem p29_B : baseOK p29_T p29_R p29_E = true := by decide +kernel
def p29_Z : List SliceD := []
theorem p29_Y : ∀ s ∈ p29_Z, SliceN p29_R p29_T s := by intro s h; cases h
noncomputable def p29_C : List (Nat × List (Nat × Nat × Nat)) := []
def p29_P : List (Nat × Nat) := [(4,6),(5,6),(4,7),(2,6),(3,6),(2,7),(16,24),(5,13),(12,13),(9,24),(8,24),(9,13),(6,12),(6,20),(6,18)]
noncomputable def p29_K : List CutV := p29_C.map (mkCut p29_Z)
theorem p29_W : ∀ c ∈ p29_K, CutP p29_R p29_T c := cutsGood p29_Y (by decide +kernel)
theorem p29_Q : p29_P.all (sepOK p29_T) = true := by decide +kernel
def p29_D3 : List StD := []
theorem p29_I3 : LevelN p29_R p29_T 3 p29_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p29_D4 : List StD := [
mkSt [w2,w6,w0,w1,w3] 0x2bf3b72eb1c3834302c241c14100820042800180d00780]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p29_C4x0 : levelOK p29_T p29_K p29_P 3 (p29_D3.map Prod.fst) ((p29_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p29_I4 : LevelN p29_R p29_T 4 p29_D4 := levelStep p29_B p29_W p29_Q p29_I3 (chunks 64 p29_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p29_C4x0
  ))
theorem p29_L : LowN p29_R p29_T 5 := lowSearch p29_B p29_I4 (by decide +kernel)
def p30_T : Nat := 0xf8c8f800f8c8f800f8c8f800f8c8f800
def p30_R : List Nat := [0, 1, 2, 3, 4]
def p30_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,3,19)]
theorem p30_B : baseOK p30_T p30_R p30_E = true := by decide +kernel
def p30_Z : List SliceD := []
theorem p30_Y : ∀ s ∈ p30_Z, SliceN p30_R p30_T s := by intro s h; cases h
noncomputable def p30_C : List (Nat × List (Nat × Nat × Nat)) := []
def p30_P : List (Nat × Nat) := [(20,22),(9,11),(10,11),(9,12),(8,12),(4,12),(2,11),(3,19),(2,19),(3,11),(7,19),(12,20)]
noncomputable def p30_K : List CutV := p30_C.map (mkCut p30_Z)
theorem p30_W : ∀ c ∈ p30_K, CutP p30_R p30_T c := cutsGood p30_Y (by decide +kernel)
theorem p30_Q : p30_P.all (sepOK p30_T) = true := by decide +kernel
def p30_D3 : List StD := []
theorem p30_I3 : LevelN p30_R p30_T 3 p30_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p30_D4 : List StD := [
mkSt [w2,w6,w0,w1,w3] 0x32e800269c02c282420180c10081c14040100600]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p30_C4x0 : levelOK p30_T p30_K p30_P 3 (p30_D3.map Prod.fst) ((p30_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p30_I4 : LevelN p30_R p30_T 4 p30_D4 := levelStep p30_B p30_W p30_Q p30_I3 (chunks 64 p30_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p30_C4x0
  ))
theorem p30_L : LowN p30_R p30_T 5 := lowSearch p30_B p30_I4 (by decide +kernel)
def p31_T : Nat := 0xfffff8c8fffff8c8fffff8c8fffff8c8
def p31_R : List Nat := [0, 1, 2, 3, 4]
def p31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,4,12),(4,0,16)]
theorem p31_B : baseOK p31_T p31_R p31_E = true := by decide +kernel
def p31_Z : List SliceD := []
theorem p31_Y : ∀ s ∈ p31_Z, SliceN p31_R p31_T s := by intro s h; cases h
noncomputable def p31_C : List (Nat × List (Nat × Nat × Nat)) := []
def p31_P : List (Nat × Nat) := [(4,6),(1,3),(2,3),(9,12),(2,6),(3,10),(2,11),(1,16),(0,16),(3,9),(1,11),(2,16),(6,10),(0,12),(4,16),(8,16),(4,12)]
noncomputable def p31_K : List CutV := p31_C.map (mkCut p31_Z)
theorem p31_W : ∀ c ∈ p31_K, CutP p31_R p31_T c := cutsGood p31_Y (by decide +kernel)
theorem p31_Q : p31_P.all (sepOK p31_T) = true := by decide +kernel
def p31_D3 : List StD := []
theorem p31_I3 : LevelN p31_R p31_T 3 p31_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p31_D4 : List StD := [
mkSt [w2,w6,w0,w1,w3] 0x8c1ee6818b5004038342c281c180c3c302414100820040140880]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p31_C4x0 : levelOK p31_T p31_K p31_P 3 (p31_D3.map Prod.fst) ((p31_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p31_I4 : LevelN p31_R p31_T 4 p31_D4 := levelStep p31_B p31_W p31_Q p31_I3 (chunks 64 p31_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p31_C4x0
  ))
theorem p31_L : LowN p31_R p31_T 5 := lowSearch p31_B p31_I4 (by decide +kernel)
def p25_T : Nat := 0xfffff8c8fa00f800fffff8c8fa00f800
def p25_R : List Nat := [0, 1, 2, 3, 4, 5]
def p25_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,9,25),(5,3,35)]
theorem p25_B : baseOK p25_T p25_R p25_E = true := by decide +kernel
theorem p25_S0 : SliceN p25_R p25_T (0x55555555555555555555555555555555,5,[1, 2, 3, 4, 5]) := mkSlice (w:=0) p25_B p13_B p13_L (by decide +kernel)
theorem p25_S1 : SliceN p25_R p25_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4, 5]) := mkSlice (w:=1) p25_B p26_B p26_L (by decide +kernel)
theorem p25_S2 : SliceN p25_R p25_T (0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4, 5]) := mkSlice (w:=2) p25_B p15_B p15_L (by decide +kernel)
theorem p25_S3 : SliceN p25_R p25_T (0xaaaa0000aaaa0000aaaa0000aaaa,4,[1, 2, 3, 5]) := mkSlice (w:=1) p25_B p28_B p28_L (by decide +kernel)
theorem p25_S4 : SliceN p25_R p25_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0, 1, 3, 4, 5]) := mkSlice (w:=0) p25_B p14_B p14_L (by decide +kernel)
theorem p25_S5 : SliceN p25_R p25_T (0xf000f000f000f000f000f000f000f00,4,[0, 1, 4, 5]) := mkSlice (w:=8) p25_B p16_B p16_L (by decide +kernel)
theorem p25_S6 : SliceN p25_R p25_T (0x44444444444444444444444444444444,4,[2, 3, 4, 5]) := mkSlice (w:=2) p25_B p6_B p6_L (by decide +kernel)
theorem p25_S7 : SliceN p25_R p25_T (0x33333333333333333333333333333333,5,[0, 2, 3, 4, 5]) := mkSlice (w:=0) p25_B p29_B p29_L (by decide +kernel)
theorem p25_S8 : SliceN p25_R p25_T (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,4,[0, 3, 4, 5]) := mkSlice (w:=2) p25_B p6_B p6_L (by decide +kernel)
theorem p25_S9 : SliceN p25_R p25_T (0xffff000000000000ffff00000000,4,[0, 1, 2, 3]) := mkSlice (w:=32) p25_B p27_B p27_L (by decide +kernel)
theorem p25_S10 : SliceN p25_R p25_T (0x22222222222222222222222222222222,4,[2, 3, 4, 5]) := mkSlice (w:=1) p25_B p27_B p27_L (by decide +kernel)
theorem p25_S11 : SliceN p25_R p25_T (0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0, 1, 2, 4, 5]) := mkSlice (w:=8) p25_B p23_B p23_L (by decide +kernel)
theorem p25_S12 : SliceN p25_R p25_T (0xffff0000ffff0000ffff0000ffff,5,[0, 1, 2, 3, 5]) := mkSlice (w:=0) p25_B p30_B p30_L (by decide +kernel)
theorem p25_S13 : SliceN p25_R p25_T (0xffffffff00000000ffffffff00000000,5,[0, 1, 2, 3, 4]) := mkSlice (w:=32) p25_B p31_B p31_L (by decide +kernel)
def p25_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1, 2, 3, 4, 5]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4, 5]),(0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4, 5]),(0xaaaa0000aaaa0000aaaa0000aaaa,4,[1, 2, 3, 5]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0, 1, 3, 4, 5]),(0xf000f000f000f000f000f000f000f00,4,[0, 1, 4, 5]),(0x44444444444444444444444444444444,4,[2, 3, 4, 5]),(0x33333333333333333333333333333333,5,[0, 2, 3, 4, 5]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,4,[0, 3, 4, 5]),(0xffff000000000000ffff00000000,4,[0, 1, 2, 3]),(0x22222222222222222222222222222222,4,[2, 3, 4, 5]),(0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0, 1, 2, 4, 5]),(0xffff0000ffff0000ffff0000ffff,5,[0, 1, 2, 3, 5]),(0xffffffff00000000ffffffff00000000,5,[0, 1, 2, 3, 4])]
theorem p25_Y : ∀ s ∈ p25_Z, SliceN p25_R p25_T s := by
  unfold p25_Z
  simp only [List.forall_mem_cons]
  exact ⟨p25_S0,p25_S1,p25_S2,p25_S3,p25_S4,p25_S5,p25_S6,p25_S7,p25_S8,p25_S9,p25_S10,p25_S11,p25_S12,p25_S13,by simp⟩
noncomputable def p25_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2,dC 0x2010203,dC 0x4,dC 0x5,dC 0x6,dC 0x7,dC 0x8,dC 0x3,dC 0x9,dC 0xa,dC 0xb,dC 0xc,dC 0xd,dC 0xe]
def p25_P : List (Nat × Nat) := [(24,25),(10,11),(9,12),(9,11),(36,38),(4,12),(9,25),(34,48),(16,48),(3,11),(36,49),(41,44),(34,35),(1,25),(36,44),(32,48),(8,12),(10,14),(34,50),(12,24),(6,38),(34,38),(36,52),(24,28),(17,25),(24,56),(9,13),(42,56),(3,35),(33,35),(42,43),(41,43),(40,44),(40,56),(12,36)]
noncomputable def p25_K : List CutV := p25_C.map (mkCut p25_Z)
theorem p25_W : ∀ c ∈ p25_K, CutP p25_R p25_T c := cutsGood p25_Y (by decide +kernel)
theorem p25_Q : p25_P.all (sepOK p25_T) = true := by decide +kernel
def p25_D4 : List StD := []
theorem p25_I4 : LevelN p25_R p25_T 4 p25_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p25_D5 : List StD := [
mkSt [w94,w12,w0,w1,w3,w5] 0xe83dcd5b0ec5212841c383420403024081c10044c5018140c0140800,
mkSt [w2,w6,w304,w0,w3,w5] 0x1183dcd3b16a3a4c84983c545c3834101c44300824040c1840140140880,
mkSt [w2,w6,w0,w1,w3,w305] 0x128c1ee7b5895a8ea41c3c2034545c101c4430240804380c1814400140900]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p25_C5x0 : levelOK p25_T p25_K p25_P 4 (p25_D4.map Prod.fst) ((p25_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p25_I5 : LevelN p25_R p25_T 5 p25_D5 := levelStep p25_B p25_W p25_Q p25_I4 (chunks 64 p25_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p25_C5x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p25_D6 : List StD := [
mkSt [w6,w0,w9,w1,w3,w5] 0x205fa19b211b98d6cb81520c4b8906c3c3834302c2824201c04181400080c1001400000401000800d58806,
mkSt [w12,w6,w0,w1,w3,w5] 0x44992224078bd1af5ed58b504bc3860505c244430040c6458105448002018401401800400150983,
mkSt [w2,w0,w1,w3,w36,w5] 0x1b0b201d1a984302d6d2c0048d000001838640c1c5c145404680020246c104002802401800d58804,
mkSt [w94,w2,w0,w1,w3,w5] 0x44992224068fd5bf46b412d5aac3860505c306824440c0464005410182058401402c02001d50983,
mkSt [w2,w6,w0,w1,w3,w50,w5] 0xd100b0b2898000649c886710514118307038246050580c5c042010001402400d10682,
mkSt [w97,w2,w6,w0,w1,w3,w5] 0x4bd2ff34ec3acc6328c049107305058241c10403c5474300814180c0001508781,
mkSt [w148,w2,w6,w0,w1,w3,w5] 0x81e7d071039a38e00061630850040e3050605c3c30081814400c041c2054100002948801,
mkSt [w2,w6,w0,w303,w1,w3,w5] 0x46939460e7a9cc6a98b49d4941c20346484385c801c7c4424780804880c1814400140a00]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p25_C6x0 : levelOK p25_T p25_K p25_P 5 (p25_D5.map Prod.fst) ((p25_D6.drop (0*64)).take 64) = true := by decide +kernel
theorem p25_I6 : LevelN p25_R p25_T 6 p25_D6 := levelStep p25_B p25_W p25_Q p25_I5 (chunks 64 p25_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p25_C6x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p25_D7 : List StD := [
mkSt [w2,w6,w0,w1,w3,w5] 0x11a7d41df4e75c9e8e88642968ae66283402060505c0438541c08100c30001858144003801402803403001002001c0040016088a]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p25_C7x0 : levelOK p25_T p25_K p25_P 6 (p25_D6.map Prod.fst) ((p25_D7.drop (0*64)).take 64) = true := by decide +kernel
theorem p25_I7 : LevelN p25_R p25_T 7 p25_D7 := levelStep p25_B p25_W p25_Q p25_I6 (chunks 64 p25_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p25_C7x0
  ))
theorem p25_L : LowN p25_R p25_T 8 := lowSearch p25_B p25_I7 (by decide +kernel)
def p32_T : Nat := 0xfac0fac0fac0fac0fac0fac0fac0fac0
def p32_R : List Nat := [0, 1, 2, 3]
def p32_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem p32_B : baseOK p32_T p32_R p32_E = true := by decide +kernel
def p32_Z : List SliceD := []
theorem p32_Y : ∀ s ∈ p32_Z, SliceN p32_R p32_T s := by intro s h; cases h
noncomputable def p32_C : List (Nat × List (Nat × Nat × Nat)) := []
def p32_P : List (Nat × Nat) := [(4,6),(5,6),(4,7),(2,6),(3,6),(2,7),(4,12),(1,9),(8,12),(3,9)]
noncomputable def p32_K : List CutV := p32_C.map (mkCut p32_Z)
theorem p32_W : ∀ c ∈ p32_K, CutP p32_R p32_T c := cutsGood p32_Y (by decide +kernel)
theorem p32_Q : p32_P.all (sepOK p32_T) = true := by decide +kernel
def p32_D2 : List StD := []
theorem p32_I2 : LevelN p32_R p32_T 2 p32_D2 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p32_D3 : List StD := [
mkSt [w2,w6,w0,w1] 0x26a61d824201c1408100400180d00500]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p32_C3x0 : levelOK p32_T p32_K p32_P 2 (p32_D2.map Prod.fst) ((p32_D3.drop (0*64)).take 64) = true := by decide +kernel
theorem p32_I3 : LevelN p32_R p32_T 3 p32_D3 := levelStep p32_B p32_W p32_Q p32_I2 (chunks 64 p32_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p32_C3x0
  ))
theorem p32_L : LowN p32_R p32_T 4 := lowSearch p32_B p32_I3 (by decide +kernel)
def p34_T : Nat := 0xe8c80000e8c80000e8c80000e8c80000
def p34_R : List Nat := [0, 1, 2, 3, 4]
def p34_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,18,22),(3,21,29),(4,3,19)]
theorem p34_B : baseOK p34_T p34_R p34_E = true := by decide +kernel
theorem p34_S0 : SliceN p34_R p34_T (0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0, 1, 2, 4]) := mkSlice (w:=8) p34_B p18_B p18_L (by decide +kernel)
def p34_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0, 1, 2, 4])]
theorem p34_Y : ∀ s ∈ p34_Z, SliceN p34_R p34_T s := by
  unfold p34_Z
  simp only [List.forall_mem_cons]
  exact ⟨p34_S0,by simp⟩
noncomputable def p34_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p34_P : List (Nat × Nat) := [(20,22),(28,29),(17,19),(18,19),(18,22),(25,29)]
noncomputable def p34_K : List CutV := p34_C.map (mkCut p34_Z)
theorem p34_W : ∀ c ∈ p34_K, CutP p34_R p34_T c := cutsGood p34_Y (by decide +kernel)
theorem p34_Q : p34_P.all (sepOK p34_T) = true := by decide +kernel
def p34_D4 : List StD := []
theorem p34_I4 : LevelN p34_R p34_T 4 p34_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p34_D5 : List StD := [
mkSt [w2,w6,w0,w1,w3] 0x14100c08040000000301]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p34_C5x0 : levelOK p34_T p34_K p34_P 4 (p34_D4.map Prod.fst) ((p34_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p34_I5 : LevelN p34_R p34_T 5 p34_D5 := levelStep p34_B p34_W p34_Q p34_I4 (chunks 64 p34_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p34_C5x0
  ))
theorem p34_L : LowN p34_R p34_T 6 := lowSearch p34_B p34_I5 (by decide +kernel)
def p36_T : Nat := 0xe8c8e8c8e8c8e8c8e8c8e8c8e8c8e8c8
def p36_R : List Nat := [0, 1, 2, 3]
def p36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13)]
theorem p36_B : baseOK p36_T p36_R p36_E = true := by decide +kernel
theorem p36_S0 : SliceN p36_R p36_T (0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0, 1, 2]) := mkSlice (w:=8) p36_B p19_B p19_L (by decide +kernel)
def p36_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0, 1, 2])]
theorem p36_Y : ∀ s ∈ p36_Z, SliceN p36_R p36_T s := by
  unfold p36_Z
  simp only [List.forall_mem_cons]
  exact ⟨p36_S0,by simp⟩
noncomputable def p36_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p36_P : List (Nat × Nat) := [(4,6),(12,13),(1,3),(2,3),(2,6),(9,13)]
noncomputable def p36_K : List CutV := p36_C.map (mkCut p36_Z)
theorem p36_W : ∀ c ∈ p36_K, CutP p36_R p36_T c := cutsGood p36_Y (by decide +kernel)
theorem p36_Q : p36_P.all (sepOK p36_T) = true := by decide +kernel
def p36_D3 : List StD := []
theorem p36_I3 : LevelN p36_R p36_T 3 p36_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p36_D4 : List StD := [
mkSt [w2,w6,w0,w1] 0x14100c08040000000301]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p36_C4x0 : levelOK p36_T p36_K p36_P 3 (p36_D3.map Prod.fst) ((p36_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p36_I4 : LevelN p36_R p36_T 4 p36_D4 := levelStep p36_B p36_W p36_Q p36_I3 (chunks 64 p36_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p36_C4x0
  ))
theorem p36_L : LowN p36_R p36_T 5 := lowSearch p36_B p36_I4 (by decide +kernel)
def p35_T : Nat := 0xf8e8c8c8f8e8c8c8f8e8c8c8f8e8c8c8
def p35_R : List Nat := [0, 1, 2, 3, 4]
def p35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,20,28),(4,5,21)]
theorem p35_B : baseOK p35_T p35_R p35_E = true := by decide +kernel
theorem p35_S0 : SliceN p35_R p35_T (0xff00ff00ff00ff00ff00ff00ff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) p35_B p36_B p36_L (by decide +kernel)
def p35_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0, 1, 2, 4])]
theorem p35_Y : ∀ s ∈ p35_Z, SliceN p35_R p35_T s := by
  unfold p35_Z
  simp only [List.forall_mem_cons]
  exact ⟨p35_S0,by simp⟩
noncomputable def p35_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p35_P : List (Nat × Nat) := [(4,6),(20,21),(1,3),(2,3),(2,6),(17,21),(20,28)]
noncomputable def p35_K : List CutV := p35_C.map (mkCut p35_Z)
theorem p35_W : ∀ c ∈ p35_K, CutP p35_R p35_T c := cutsGood p35_Y (by decide +kernel)
theorem p35_Q : p35_P.all (sepOK p35_T) = true := by decide +kernel
def p35_D4 : List StD := []
theorem p35_I4 : LevelN p35_R p35_T 4 p35_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p35_D5 : List StD := [
mkSt [w2,w6,w0,w1,w3] 0x1814100c08040000000381]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p35_C5x0 : levelOK p35_T p35_K p35_P 4 (p35_D4.map Prod.fst) ((p35_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p35_I5 : LevelN p35_R p35_T 5 p35_D5 := levelStep p35_B p35_W p35_Q p35_I4 (chunks 64 p35_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p35_C5x0
  ))
theorem p35_L : LowN p35_R p35_T 6 := lowSearch p35_B p35_I5 (by decide +kernel)
def p33_T : Nat := 0xf8e8c8c8f8000000f8e8c8c8f8000000
def p33_R : List Nat := [0, 1, 2, 3, 4, 5]
def p33_E : List (Nat × Nat × Nat) := [(0,26,27),(1,25,27),(2,24,28),(3,19,27),(4,11,27),(5,3,35)]
theorem p33_B : baseOK p33_T p33_R p33_E = true := by decide +kernel
theorem p33_S0 : SliceN p33_R p33_T (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,4,[1, 3, 4, 5]) := mkSlice (w:=5) p33_B p32_B p32_L (by decide +kernel)
theorem p33_S1 : SliceN p33_R p33_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4, 5]) := mkSlice (w:=1) p33_B p11_B p11_L (by decide +kernel)
theorem p33_S2 : SliceN p33_R p33_T (0xff00ff00ff00ff00ff00ff00ff00ff,6,[0, 1, 2, 4, 5]) := mkSlice (w:=0) p33_B p34_B p34_L (by decide +kernel)
theorem p33_S3 : SliceN p33_R p33_T (0xffff0000ffff0000ffff0000ffff0000,6,[0, 1, 2, 3, 5]) := mkSlice (w:=16) p33_B p17_B p17_L (by decide +kernel)
theorem p33_S4 : SliceN p33_R p33_T (0xffffffff00000000ffffffff00000000,6,[0, 1, 2, 3, 4]) := mkSlice (w:=32) p33_B p35_B p35_L (by decide +kernel)
def p33_Z : List SliceD := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,4,[1, 3, 4, 5]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4, 5]),(0xff00ff00ff00ff00ff00ff00ff00ff,6,[0, 1, 2, 4, 5]),(0xffff0000ffff0000ffff0000ffff0000,6,[0, 1, 2, 3, 5]),(0xffffffff00000000ffffffff00000000,6,[0, 1, 2, 3, 4])]
theorem p33_Y : ∀ s ∈ p33_Z, SliceN p33_R p33_T s := by
  unfold p33_Z
  simp only [List.forall_mem_cons]
  exact ⟨p33_S0,p33_S1,p33_S2,p33_S3,p33_S4,by simp⟩
noncomputable def p33_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2,dC 0x3,dC 0x4,dC 0x5]
def p33_P : List (Nat × Nat) := [(26,27),(25,27),(24,28),(25,28),(26,28),(19,27),(16,28),(11,27),(8,28),(6,38),(3,35),(36,38),(20,28),(12,28),(37,53),(11,35),(24,29),(24,30),(21,53),(52,53),(25,29),(21,29),(24,27),(26,30),(22,30),(14,30)]
noncomputable def p33_K : List CutV := p33_C.map (mkCut p33_Z)
theorem p33_W : ∀ c ∈ p33_K, CutP p33_R p33_T c := cutsGood p33_Y (by decide +kernel)
theorem p33_Q : p33_P.all (sepOK p33_T) = true := by decide +kernel
def p33_D4 : List StD := []
theorem p33_I4 : LevelN p33_R p33_T 4 p33_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p33_D5 : List StD := [
mkSt [w306,w2,w6,w1,w3,w5] 0xf83d8c62dcd62dc961c3c3834302c282018100c241408001c0540800,
mkSt [w130,w6,w0,w1,w3,w5] 0x3372e240001e1dc03c382808301c4c24143400042d00680]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p33_C5x0 : levelOK p33_T p33_K p33_P 4 (p33_D4.map Prod.fst) ((p33_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p33_I5 : LevelN p33_R p33_T 5 p33_D5 := levelStep p33_B p33_W p33_Q p33_I4 (chunks 64 p33_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p33_C5x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p33_D6 : List StD := [
mkSt [w138,w2,w6,w0,w1,w3,w5] 0x7a079449071241a1801185d4490200303c384844402c281c1404000c0824303400148801,
mkSt [w24,w2,w6,w0,w1,w3,w5] 0x2e4b8ad4c5aa0c7b92d62d4941c3c284434305848385450044c002c0824141d40900,
mkSt [w2,w143,w6,w0,w1,w3,w5] 0x73dc3689885ab283980901ca5203c381c4830042464605c4c0028143400108781,
mkSt [w32,w2,w6,w0,w1,w3,w5] 0x3e0f72d4c5a9a759ce762d4941c3c382844483430082c4c5c0424141c0140800]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p33_C6x0 : levelOK p33_T p33_K p33_P 5 (p33_D5.map Prod.fst) ((p33_D6.drop (0*64)).take 64) = true := by decide +kernel
theorem p33_I6 : LevelN p33_R p33_T 6 p33_D6 := levelStep p33_B p33_W p33_Q p33_I5 (chunks 64 p33_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p33_C6x0
  ))
set_option maxHeartbeats 0 in
noncomputable def p33_D7 : List StD := [
mkSt [w2,w6,w0,w1,w3,w5] 0x355ad36ccb79665ba0f5a2b4060284814041c5c24343008004c2c01000c00800000518685]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p33_C7x0 : levelOK p33_T p33_K p33_P 6 (p33_D6.map Prod.fst) ((p33_D7.drop (0*64)).take 64) = true := by decide +kernel
theorem p33_I7 : LevelN p33_R p33_T 7 p33_D7 := levelStep p33_B p33_W p33_Q p33_I6 (chunks 64 p33_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p33_C7x0
  ))
theorem p33_L : LowN p33_R p33_T 8 := lowSearch p33_B p33_I7 (by decide +kernel)
def p37_T : Nat := 0xffffeeeee000e000ffffeeeee000e000
def p37_R : List Nat := [0, 1, 2, 3, 4, 5]
def p37_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,32,48),(5,1,33)]
theorem p37_B : baseOK p37_T p37_R p37_E = true := by decide +kernel
theorem p37_S0 : SliceN p37_R p37_T (0x55555555555555555555555555555555,5,[1, 2, 3, 4, 5]) := mkSlice (w:=0) p37_B p5_B p5_L (by decide +kernel)
def p37_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1, 2, 3, 4, 5])]
theorem p37_Y : ∀ s ∈ p37_Z, SliceN p37_R p37_T s := by
  unfold p37_Z
  simp only [List.forall_mem_cons]
  exact ⟨p37_S0,by simp⟩
noncomputable def p37_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p37_P : List (Nat × Nat) := [(12,13)]
noncomputable def p37_K : List CutV := p37_C.map (mkCut p37_Z)
theorem p37_W : ∀ c ∈ p37_K, CutP p37_R p37_T c := cutsGood p37_Y (by decide +kernel)
theorem p37_Q : p37_P.all (sepOK p37_T) = true := by decide +kernel
def p37_D4 : List StD := []
theorem p37_I4 : LevelN p37_R p37_T 4 p37_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p37_D5 : List StD := [
mkSt [w2,w6,w0,w1,w3,w5] 0x81]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p37_C5x0 : levelOK p37_T p37_K p37_P 4 (p37_D4.map Prod.fst) ((p37_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p37_I5 : LevelN p37_R p37_T 5 p37_D5 := levelStep p37_B p37_W p37_Q p37_I4 (chunks 64 p37_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p37_C5x0
  ))
theorem p37_L : LowN p37_R p37_T 6 := lowSearch p37_B p37_I5 (by decide +kernel)
def p38_T : Nat := 0xfffffeccf000f000fffffeccf000f000
def p38_R : List Nat := [0, 1, 2, 3, 4, 5]
def p38_E : List (Nat × Nat × Nat) := [(0,40,41),(1,32,34),(2,8,12),(3,4,12),(4,32,48),(5,2,34)]
theorem p38_B : baseOK p38_T p38_R p38_E = true := by decide +kernel
theorem p38_S0 : SliceN p38_R p38_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4, 5]) := mkSlice (w:=1) p38_B p9_B p9_L (by decide +kernel)
def p38_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4, 5])]
theorem p38_Y : ∀ s ∈ p38_Z, SliceN p38_R p38_T s := by
  unfold p38_Z
  simp only [List.forall_mem_cons]
  exact ⟨p38_S0,by simp⟩
noncomputable def p38_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p38_P : List (Nat × Nat) := [(32,34),(33,34),(32,35),(8,12),(9,12),(8,13),(4,12),(5,12),(4,13),(40,41),(33,48),(32,48),(2,34),(2,35),(10,12),(6,12)]
noncomputable def p38_K : List CutV := p38_C.map (mkCut p38_Z)
theorem p38_W : ∀ c ∈ p38_K, CutP p38_R p38_T c := cutsGood p38_Y (by decide +kernel)
theorem p38_Q : p38_P.all (sepOK p38_T) = true := by decide +kernel
def p38_D4 : List StD := []
theorem p38_I4 : LevelN p38_R p38_T 4 p38_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p38_D5 : List StD := [
mkSt [w2,w6,w0,w1,w3,w5] 0x3c3834302c2824201c1814100c08040000000801]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p38_C5x0 : levelOK p38_T p38_K p38_P 4 (p38_D4.map Prod.fst) ((p38_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p38_I5 : LevelN p38_R p38_T 5 p38_D5 := levelStep p38_B p38_W p38_Q p38_I4 (chunks 64 p38_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p38_C5x0
  ))
theorem p38_L : LowN p38_R p38_T 6 := lowSearch p38_B p38_I5 (by decide +kernel)
def p39_T : Nat := 0xffffe8c800000000ffffe8c800000000
def p39_R : List Nat := [0, 1, 2, 3, 4, 5]
def p39_E : List (Nat × Nat × Nat) := [(0,34,35),(1,33,35),(2,34,38),(3,37,45),(4,32,48),(5,3,35)]
theorem p39_B : baseOK p39_T p39_R p39_E = true := by decide +kernel
theorem p39_S0 : SliceN p39_R p39_T (0xff00ff00ff00ff00ff00ff00ff00ff00,6,[0, 1, 2, 4, 5]) := mkSlice (w:=8) p39_B p22_B p22_L (by decide +kernel)
def p39_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[0, 1, 2, 4, 5])]
theorem p39_Y : ∀ s ∈ p39_Z, SliceN p39_R p39_T s := by
  unfold p39_Z
  simp only [List.forall_mem_cons]
  exact ⟨p39_S0,by simp⟩
noncomputable def p39_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p39_P : List (Nat × Nat) := [(36,38),(44,45),(33,35),(34,35),(34,38),(41,45)]
noncomputable def p39_K : List CutV := p39_C.map (mkCut p39_Z)
theorem p39_W : ∀ c ∈ p39_K, CutP p39_R p39_T c := cutsGood p39_Y (by decide +kernel)
theorem p39_Q : p39_P.all (sepOK p39_T) = true := by decide +kernel
def p39_D5 : List StD := []
theorem p39_I5 : LevelN p39_R p39_T 5 p39_D5 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p39_D6 : List StD := [
mkSt [w2,w6,w0,w1,w3,w5] 0x14100c08040000000301]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p39_C6x0 : levelOK p39_T p39_K p39_P 5 (p39_D5.map Prod.fst) ((p39_D6.drop (0*64)).take 64) = true := by decide +kernel
theorem p39_I6 : LevelN p39_R p39_T 6 p39_D6 := levelStep p39_B p39_W p39_Q p39_I5 (chunks 64 p39_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p39_C6x0
  ))
theorem p39_L : LowN p39_R p39_T 7 := lowSearch p39_B p39_I6 (by decide +kernel)
def p41_T : Nat := 0xffffe8c8ffffe8c8ffffe8c8ffffe8c8
def p41_R : List Nat := [0, 1, 2, 3, 4]
def p41_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13),(4,0,16)]
theorem p41_B : baseOK p41_T p41_R p41_E = true := by decide +kernel
theorem p41_S0 : SliceN p41_R p41_T (0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0, 1, 2, 4]) := mkSlice (w:=8) p41_B p21_B p21_L (by decide +kernel)
def p41_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0, 1, 2, 4])]
theorem p41_Y : ∀ s ∈ p41_Z, SliceN p41_R p41_T s := by
  unfold p41_Z
  simp only [List.forall_mem_cons]
  exact ⟨p41_S0,by simp⟩
noncomputable def p41_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p41_P : List (Nat × Nat) := [(4,6),(12,13),(1,3),(2,3),(2,6),(9,13)]
noncomputable def p41_K : List CutV := p41_C.map (mkCut p41_Z)
theorem p41_W : ∀ c ∈ p41_K, CutP p41_R p41_T c := cutsGood p41_Y (by decide +kernel)
theorem p41_Q : p41_P.all (sepOK p41_T) = true := by decide +kernel
def p41_D4 : List StD := []
theorem p41_I4 : LevelN p41_R p41_T 4 p41_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p41_D5 : List StD := [
mkSt [w2,w6,w0,w1,w3] 0x14100c08040000000301]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p41_C5x0 : levelOK p41_T p41_K p41_P 4 (p41_D4.map Prod.fst) ((p41_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p41_I5 : LevelN p41_R p41_T 5 p41_D5 := levelStep p41_B p41_W p41_Q p41_I4 (chunks 64 p41_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p41_C5x0
  ))
theorem p41_L : LowN p41_R p41_T 6 := lowSearch p41_B p41_I5 (by decide +kernel)
def p40_T : Nat := 0xfffffffff8e8c8c8fffffffff8e8c8c8
def p40_R : List Nat := [0, 1, 2, 3, 4, 5]
def p40_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,20,28),(4,5,21),(5,0,32)]
theorem p40_B : baseOK p40_T p40_R p40_E = true := by decide +kernel
theorem p40_S0 : SliceN p40_R p40_T (0xff00ff00ff00ff00ff00ff00ff00ff,6,[0, 1, 2, 4, 5]) := mkSlice (w:=0) p40_B p41_B p41_L (by decide +kernel)
def p40_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,6,[0, 1, 2, 4, 5])]
theorem p40_Y : ∀ s ∈ p40_Z, SliceN p40_R p40_T s := by
  unfold p40_Z
  simp only [List.forall_mem_cons]
  exact ⟨p40_S0,by simp⟩
noncomputable def p40_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p40_P : List (Nat × Nat) := [(4,6),(20,21),(1,3),(2,3),(2,6),(17,21),(20,28)]
noncomputable def p40_K : List CutV := p40_C.map (mkCut p40_Z)
theorem p40_W : ∀ c ∈ p40_K, CutP p40_R p40_T c := cutsGood p40_Y (by decide +kernel)
theorem p40_Q : p40_P.all (sepOK p40_T) = true := by decide +kernel
def p40_D5 : List StD := []
theorem p40_I5 : LevelN p40_R p40_T 5 p40_D5 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p40_D6 : List StD := [
mkSt [w2,w6,w0,w1,w3,w5] 0x1814100c08040000000381]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p40_C6x0 : levelOK p40_T p40_K p40_P 5 (p40_D5.map Prod.fst) ((p40_D6.drop (0*64)).take 64) = true := by decide +kernel
theorem p40_I6 : LevelN p40_R p40_T 6 p40_D6 := levelStep p40_B p40_W p40_Q p40_I5 (chunks 64 p40_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p40_C6x0
  ))
theorem p40_L : LowN p40_R p40_T 7 := lowSearch p40_B p40_I6 (by decide +kernel)
def p42_T : Nat := 0xffff8888a0008000ffff8888a0008000
def p42_R : List Nat := [0, 1, 2, 3, 4, 5]
def p42_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,13,29),(5,3,35)]
theorem p42_B : baseOK p42_T p42_R p42_E = true := by decide +kernel
theorem p42_S0 : SliceN p42_R p42_T (0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4, 5]) := mkSlice (w:=2) p42_B p5_B p5_L (by decide +kernel)
def p42_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4, 5])]
theorem p42_Y : ∀ s ∈ p42_Z, SliceN p42_R p42_T s := by
  unfold p42_Z
  simp only [List.forall_mem_cons]
  exact ⟨p42_S0,by simp⟩
noncomputable def p42_C : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1]
def p42_P : List (Nat × Nat) := [(28,29),(13,15),(12,15),(34,35),(25,29),(9,15),(21,29),(5,15),(34,48),(13,29),(3,35),(1,35)]
noncomputable def p42_K : List CutV := p42_C.map (mkCut p42_Z)
theorem p42_W : ∀ c ∈ p42_K, CutP p42_R p42_T c := cutsGood p42_Y (by decide +kernel)
theorem p42_Q : p42_P.all (sepOK p42_T) = true := by decide +kernel
def p42_D4 : List StD := []
theorem p42_I4 : LevelN p42_R p42_T 4 p42_D4 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p42_D5 : List StD := [
mkSt [w2,w6,w0,w1,w3,w5] 0x2c2824201c1814100c08040000000601]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p42_C5x0 : levelOK p42_T p42_K p42_P 4 (p42_D4.map Prod.fst) ((p42_D5.drop (0*64)).take 64) = true := by decide +kernel
theorem p42_I5 : LevelN p42_R p42_T 5 p42_D5 := levelStep p42_B p42_W p42_Q p42_I4 (chunks 64 p42_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p42_C5x0
  ))
theorem p42_L : LowN p42_R p42_T 6 := lowSearch p42_B p42_I5 (by decide +kernel)
def p43_T : Nat := 0xfeccf000feccf000feccf000feccf000
def p43_R : List Nat := [0, 1, 2, 3, 4]
def p43_E : List (Nat × Nat × Nat) := [(0,24,25),(1,16,18),(2,8,12),(3,4,12),(4,2,18)]
theorem p43_B : baseOK p43_T p43_R p43_E = true := by decide +kernel
def p43_Z : List SliceD := []
theorem p43_Y : ∀ s ∈ p43_Z, SliceN p43_R p43_T s := by intro s h; cases h
noncomputable def p43_C : List (Nat × List (Nat × Nat × Nat)) := []
def p43_P : List (Nat × Nat) := [(16,18),(17,18),(16,19),(8,12),(9,12),(8,13),(4,12),(5,12),(4,13),(2,18),(3,18),(2,19),(10,12),(6,12),(9,25),(17,25),(6,18)]
noncomputable def p43_K : List CutV := p43_C.map (mkCut p43_Z)
theorem p43_W : ∀ c ∈ p43_K, CutP p43_R p43_T c := cutsGood p43_Y (by decide +kernel)
theorem p43_Q : p43_P.all (sepOK p43_T) = true := by decide +kernel
def p43_D3 : List StD := []
theorem p43_I3 : LevelN p43_R p43_T 3 p43_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p43_D4 : List StD := [
mkSt [w2,w6,w0,w1,w3] 0x8460f735f041c403c3834302c28201c140810040c24001940880]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p43_C4x0 : levelOK p43_T p43_K p43_P 3 (p43_D3.map Prod.fst) ((p43_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p43_I4 : LevelN p43_R p43_T 4 p43_D4 := levelStep p43_B p43_W p43_Q p43_I3 (chunks 64 p43_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p43_C4x0
  ))
theorem p43_L : LowN p43_R p43_T 5 := lowSearch p43_B p43_I4 (by decide +kernel)
def p44_T : Nat := 0xffe0c0c0ffe0c0c0ffe0c0c0ffe0c0c0
def p44_R : List Nat := [0, 1, 2, 3, 4]
def p44_E : List (Nat × Nat × Nat) := [(0,20,21),(1,4,6),(2,2,6),(3,16,24),(4,5,21)]
theorem p44_B : baseOK p44_T p44_R p44_E = true := by decide +kernel
def p44_Z : List SliceD := []
theorem p44_Y : ∀ s ∈ p44_Z, SliceN p44_R p44_T s := by intro s h; cases h
noncomputable def p44_C : List (Nat × List (Nat × Nat × Nat)) := []
def p44_P : List (Nat × Nat) := [(4,6),(5,6),(4,7),(2,6),(3,6),(2,7),(20,21),(17,24),(16,24),(8,24),(4,21),(17,21),(6,12),(6,20),(6,10),(5,21)]
noncomputable def p44_K : List CutV := p44_C.map (mkCut p44_Z)
theorem p44_W : ∀ c ∈ p44_K, CutP p44_R p44_T c := cutsGood p44_Y (by decide +kernel)
theorem p44_Q : p44_P.all (sepOK p44_T) = true := by decide +kernel
def p44_D3 : List StD := []
theorem p44_I3 : LevelN p44_R p44_T 3 p44_D3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def p44_D4 : List StD := [
mkSt [w2,w6,w0,w1,w3] 0x831ee6b20a6183c3834302c281c14100804180024200d40800]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem p44_C4x0 : levelOK p44_T p44_K p44_P 3 (p44_D3.map Prod.fst) ((p44_D4.drop (0*64)).take 64) = true := by decide +kernel
theorem p44_I4 : LevelN p44_R p44_T 4 p44_D4 := levelStep p44_B p44_W p44_Q p44_I3 (chunks 64 p44_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact p44_C4x0
  ))
theorem p44_L : LowN p44_R p44_T 5 := lowSearch p44_B p44_I4 (by decide +kernel)
def ptopT : Nat := 0xfffffffff8e8c8c8fa000000f8000000
def ptopR : List Nat := [0, 1, 2, 3, 4, 5, 6]
def ptopE : List (Nat × Nat × Nat) := [(0,26,27),(1,25,27),(2,24,28),(3,19,27),(4,11,27),(5,25,57),(6,3,67)]
theorem ptopB : baseOK ptopT ptopR ptopE = true := by decide +kernel
theorem ptopS0 : SliceN ptopR ptopT (0x33333333333333333333333333333333,8,[0, 2, 3, 4, 5, 6]) := mkSlice (w:=0) ptopB p2_B p2_L (by decide +kernel)
theorem ptopS1 : SliceN ptopR ptopT (0x55555555555555555555555555555555,6,[1, 2, 3, 4, 5, 6]) := mkSlice (w:=0) ptopB p4_B p4_L (by decide +kernel)
theorem ptopS2 : SliceN ptopR ptopT (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[1, 2, 3, 4, 5, 6]) := mkSlice (w:=1) ptopB p7_B p7_L (by decide +kernel)
theorem ptopS3 : SliceN ptopR ptopT (0x22222222222222222222222222222222,5,[2, 3, 4, 5, 6]) := mkSlice (w:=1) ptopB p8_B p8_L (by decide +kernel)
theorem ptopS4 : SliceN ptopR ptopT (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,5,[1, 3, 4, 5, 6]) := mkSlice (w:=5) ptopB p9_B p9_L (by decide +kernel)
theorem ptopS5 : SliceN ptopR ptopT (0xaaaaaaaa00000000aaaaaaaa,5,[1, 2, 3, 4, 6]) := mkSlice (w:=1) ptopB p11_B p11_L (by decide +kernel)
theorem ptopS6 : SliceN ptopR ptopT (0xffff0000ffff0000ffff0000ffff0000,9,[0, 1, 2, 3, 5, 6]) := mkSlice (w:=16) ptopB p12_B p12_L (by decide +kernel)
theorem ptopS7 : SliceN ptopR ptopT (0x44444444444444444444444444444444,5,[2, 3, 4, 5, 6]) := mkSlice (w:=2) ptopB p5_B p5_L (by decide +kernel)
theorem ptopS8 : SliceN ptopR ptopT (0xff00ff00ff00ff00ff00ff00ff00ff00,8,[0, 1, 2, 4, 5, 6]) := mkSlice (w:=8) ptopB p25_B p25_L (by decide +kernel)
theorem ptopS9 : SliceN ptopR ptopT (0xaa00aa00aa00aa00aa00aa00aa00aa00,5,[1, 2, 4, 5, 6]) := mkSlice (w:=9) ptopB p26_B p26_L (by decide +kernel)
theorem ptopS10 : SliceN ptopR ptopT (0xa0a0a0a000000000a0a0a0a0,4,[1, 3, 4, 6]) := mkSlice (w:=5) ptopB p32_B p32_L (by decide +kernel)
theorem ptopS11 : SliceN ptopR ptopT (0x44004400440044004400440044004400,4,[2, 4, 5, 6]) := mkSlice (w:=10) ptopB p6_B p6_L (by decide +kernel)
theorem ptopS12 : SliceN ptopR ptopT (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,5,[0, 3, 4, 5, 6]) := mkSlice (w:=2) ptopB p5_B p5_L (by decide +kernel)
theorem ptopS13 : SliceN ptopR ptopT (0xcc00cc00cc00cc00cc00cc00cc00cc00,5,[0, 2, 4, 5, 6]) := mkSlice (w:=10) ptopB p15_B p15_L (by decide +kernel)
theorem ptopS14 : SliceN ptopR ptopT (0xffffffff00000000ffffffff,8,[0, 1, 2, 3, 4, 6]) := mkSlice (w:=0) ptopB p33_B p33_L (by decide +kernel)
theorem ptopS15 : SliceN ptopR ptopT (0xff00ff0000000000000000,5,[0, 1, 2, 4]) := mkSlice (w:=64) ptopB p36_B p36_L (by decide +kernel)
theorem ptopS16 : SliceN ptopR ptopT (0xffffffff0000000000000000,6,[0, 1, 2, 3, 4]) := mkSlice (w:=64) ptopB p35_B p35_L (by decide +kernel)
theorem ptopS17 : SliceN ptopR ptopT (0xcccccccccccccccccccccccccccccccc,6,[0, 2, 3, 4, 5, 6]) := mkSlice (w:=2) ptopB p37_B p37_L (by decide +kernel)
theorem ptopS18 : SliceN ptopR ptopT (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6,[0, 1, 3, 4, 5, 6]) := mkSlice (w:=4) ptopB p38_B p38_L (by decide +kernel)
theorem ptopS19 : SliceN ptopR ptopT (0xff00ff00ff00ff00ff00ff00ff00ff,7,[0, 1, 2, 4, 5, 6]) := mkSlice (w:=0) ptopB p39_B p39_L (by decide +kernel)
theorem ptopS20 : SliceN ptopR ptopT (0xcccc0000cccc0000cccc0000cccc0000,5,[0, 2, 3, 5, 6]) := mkSlice (w:=18) ptopB p15_B p15_L (by decide +kernel)
theorem ptopS21 : SliceN ptopR ptopT (0xffffffffffffffff0000000000000000,7,[0, 1, 2, 3, 4, 5]) := mkSlice (w:=64) ptopB p40_B p40_L (by decide +kernel)
theorem ptopS22 : SliceN ptopR ptopT (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0, 1, 3, 4, 5, 6]) := mkSlice (w:=0) ptopB p42_B p42_L (by decide +kernel)
theorem ptopS23 : SliceN ptopR ptopT (0x33330000333300003333000033330000,7,[0, 2, 3, 5, 6]) := mkSlice (w:=16) ptopB p3_B p3_L (by decide +kernel)
theorem ptopS24 : SliceN ptopR ptopT (0xff00ff0000000000ff00ff,6,[0, 1, 2, 4, 6]) := mkSlice (w:=0) ptopB p34_B p34_L (by decide +kernel)
theorem ptopS25 : SliceN ptopR ptopT (0xaa00aa0000000000aa00aa00,4,[1, 2, 4, 6]) := mkSlice (w:=9) ptopB p28_B p28_L (by decide +kernel)
theorem ptopS26 : SliceN ptopR ptopT (0xff00ff00ff00ff0000000000000000,6,[0, 1, 2, 4, 5]) := mkSlice (w:=64) ptopB p41_B p41_L (by decide +kernel)
theorem ptopS27 : SliceN ptopR ptopT (0xff00ff00ff00ff000000000000000000,5,[0, 1, 2, 4, 5]) := mkSlice (w:=72) ptopB p31_B p31_L (by decide +kernel)
theorem ptopS28 : SliceN ptopR ptopT (0x55005500550055005500550055005500,5,[1, 2, 4, 5, 6]) := mkSlice (w:=8) ptopB p13_B p13_L (by decide +kernel)
theorem ptopS29 : SliceN ptopR ptopT (0x20202020202020202020202020202020,4,[3, 4, 5, 6]) := mkSlice (w:=5) ptopB p10_B p10_L (by decide +kernel)
theorem ptopS30 : SliceN ptopR ptopT (0xf0f0f0f000000000f0f0f0f0,5,[0, 1, 3, 4, 6]) := mkSlice (w:=4) ptopB p43_B p43_L (by decide +kernel)
theorem ptopS31 : SliceN ptopR ptopT (0xf000f000f000f000f000f000f000f00,5,[0, 1, 4, 5, 6]) := mkSlice (w:=8) ptopB p14_B p14_L (by decide +kernel)
theorem ptopS32 : SliceN ptopR ptopT (0x22002200220022002200220022002200,4,[2, 4, 5, 6]) := mkSlice (w:=9) ptopB p27_B p27_L (by decide +kernel)
theorem ptopS33 : SliceN ptopR ptopT (0x30303030303030303030303030303030,5,[0, 3, 4, 5, 6]) := mkSlice (w:=4) ptopB p44_B p44_L (by decide +kernel)
theorem ptopS34 : SliceN ptopR ptopT (0x55550000555500005555000055550000,5,[1, 2, 3, 5, 6]) := mkSlice (w:=16) ptopB p13_B p13_L (by decide +kernel)
theorem ptopS35 : SliceN ptopR ptopT (0xf0f00000f0f00000f0f00000f0f0000,5,[0, 1, 3, 5, 6]) := mkSlice (w:=16) ptopB p14_B p14_L (by decide +kernel)
theorem ptopS36 : SliceN ptopR ptopT (0xf0000000f0000000f0000000f000000,4,[0, 1, 5, 6]) := mkSlice (w:=24) ptopB p16_B p16_L (by decide +kernel)
theorem ptopS37 : SliceN ptopR ptopT (0x44440000444400004444000044440000,4,[2, 3, 5, 6]) := mkSlice (w:=18) ptopB p6_B p6_L (by decide +kernel)
theorem ptopS38 : SliceN ptopR ptopT (0xff00ff0000000000ff00ff00,5,[0, 1, 2, 4, 6]) := mkSlice (w:=8) ptopB p30_B p30_L (by decide +kernel)
theorem ptopS39 : SliceN ptopR ptopT (0xc000c000c000c000c000c000c000c00,4,[0, 4, 5, 6]) := mkSlice (w:=10) ptopB p6_B p6_L (by decide +kernel)
theorem ptopS40 : SliceN ptopR ptopT (0xc0c00000c0c00000c0c00000c0c0000,4,[0, 3, 5, 6]) := mkSlice (w:=18) ptopB p6_B p6_L (by decide +kernel)
theorem ptopS41 : SliceN ptopR ptopT (0xff000000ff00000000000000000000,5,[0, 1, 2, 5]) := mkSlice (w:=80) ptopB p21_B p21_L (by decide +kernel)
theorem ptopS42 : SliceN ptopR ptopT (0xffff0000ffff00000000000000000000,6,[0, 1, 2, 3, 5]) := mkSlice (w:=80) ptopB p20_B p20_L (by decide +kernel)
def ptopZ : List SliceD := [(0x33333333333333333333333333333333,8,[0, 2, 3, 4, 5, 6]),(0x55555555555555555555555555555555,6,[1, 2, 3, 4, 5, 6]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[1, 2, 3, 4, 5, 6]),(0x22222222222222222222222222222222,5,[2, 3, 4, 5, 6]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,5,[1, 3, 4, 5, 6]),(0xaaaaaaaa00000000aaaaaaaa,5,[1, 2, 3, 4, 6]),(0xffff0000ffff0000ffff0000ffff0000,9,[0, 1, 2, 3, 5, 6]),(0x44444444444444444444444444444444,5,[2, 3, 4, 5, 6]),(0xff00ff00ff00ff00ff00ff00ff00ff00,8,[0, 1, 2, 4, 5, 6]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,5,[1, 2, 4, 5, 6]),(0xa0a0a0a000000000a0a0a0a0,4,[1, 3, 4, 6]),(0x44004400440044004400440044004400,4,[2, 4, 5, 6]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,5,[0, 3, 4, 5, 6]),(0xcc00cc00cc00cc00cc00cc00cc00cc00,5,[0, 2, 4, 5, 6]),(0xffffffff00000000ffffffff,8,[0, 1, 2, 3, 4, 6]),(0xff00ff0000000000000000,5,[0, 1, 2, 4]),(0xffffffff0000000000000000,6,[0, 1, 2, 3, 4]),(0xcccccccccccccccccccccccccccccccc,6,[0, 2, 3, 4, 5, 6]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6,[0, 1, 3, 4, 5, 6]),(0xff00ff00ff00ff00ff00ff00ff00ff,7,[0, 1, 2, 4, 5, 6]),(0xcccc0000cccc0000cccc0000cccc0000,5,[0, 2, 3, 5, 6]),(0xffffffffffffffff0000000000000000,7,[0, 1, 2, 3, 4, 5]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0, 1, 3, 4, 5, 6]),(0x33330000333300003333000033330000,7,[0, 2, 3, 5, 6]),(0xff00ff0000000000ff00ff,6,[0, 1, 2, 4, 6]),(0xaa00aa0000000000aa00aa00,4,[1, 2, 4, 6]),(0xff00ff00ff00ff0000000000000000,6,[0, 1, 2, 4, 5]),(0xff00ff00ff00ff000000000000000000,5,[0, 1, 2, 4, 5]),(0x55005500550055005500550055005500,5,[1, 2, 4, 5, 6]),(0x20202020202020202020202020202020,4,[3, 4, 5, 6]),(0xf0f0f0f000000000f0f0f0f0,5,[0, 1, 3, 4, 6]),(0xf000f000f000f000f000f000f000f00,5,[0, 1, 4, 5, 6]),(0x22002200220022002200220022002200,4,[2, 4, 5, 6]),(0x30303030303030303030303030303030,5,[0, 3, 4, 5, 6]),(0x55550000555500005555000055550000,5,[1, 2, 3, 5, 6]),(0xf0f00000f0f00000f0f00000f0f0000,5,[0, 1, 3, 5, 6]),(0xf0000000f0000000f0000000f000000,4,[0, 1, 5, 6]),(0x44440000444400004444000044440000,4,[2, 3, 5, 6]),(0xff00ff0000000000ff00ff00,5,[0, 1, 2, 4, 6]),(0xc000c000c000c000c000c000c000c00,4,[0, 4, 5, 6]),(0xc0c00000c0c00000c0c00000c0c0000,4,[0, 3, 5, 6]),(0xff000000ff00000000000000000000,5,[0, 1, 2, 5]),(0xffff0000ffff00000000000000000000,6,[0, 1, 2, 3, 5])]
theorem ptopY : ∀ s ∈ ptopZ, SliceN ptopR ptopT s := by
  unfold ptopZ
  simp only [List.forall_mem_cons]
  exact ⟨ptopS0,ptopS1,ptopS2,ptopS3,ptopS4,ptopS5,ptopS6,ptopS7,ptopS8,ptopS9,ptopS10,ptopS11,ptopS12,ptopS13,ptopS14,ptopS15,ptopS16,ptopS17,ptopS18,ptopS19,ptopS20,ptopS21,ptopS22,ptopS23,ptopS24,ptopS25,ptopS26,ptopS27,ptopS28,ptopS29,ptopS30,ptopS31,ptopS32,ptopS33,ptopS34,ptopS35,ptopS36,ptopS37,ptopS38,ptopS39,ptopS40,ptopS41,ptopS42,by simp⟩
noncomputable def ptopC : List (Nat × List (Nat × Nat × Nat)) := [dC 0x1,dC 0x2,dC 0x3,dC 0x4,dC 0x5,dC 0x6,dC 0x2010202010307,dC 0x8,dC 0x2010201,dC 0x3010202010209,dC 0x3010202010207,dC 0xa,dC 0x2010301,dC 0x2010203010309,dC 0x2010203010307,dC 0xb,dC 0xc,dC 0xd,dC 0xe,dC 0x5020202010207,dC 0x5010203,dC 0x4010205,dC 0x5010301,dC 0x5020207050402010207,dC 0x201020f,dC 0x2010210,dC 0x706010201020f,dC 0x2010211,dC 0x2010101,dC 0x7030102010207,dC 0x7020403010207,dC 0x12,dC 0x13,dC 0x14,dC 0x9,dC 0x7030202010207,dC 0x7040102010201,dC 0x15,dC 0x703020201020f,dC 0x16,dC 0x7030402010209,dC 0x7030402010207,dC 0x2010401,dC 0x17,dC 0x7030302010209,dC 0x7030302010207,dC 0x2010209,dC 0x2010207,dC 0x5010201,dC 0x7050202010207,dC 0x7060105010201,dC 0x6050104010218,dC 0x2010219,dC 0x7050402010209,dC 0x7050402010207,dC 0x1a,dC 0x2010216,dC 0x6010101,dC 0x201021b,dC 0x7060102010209,dC 0x7060102010207,dC 0x6010401,dC 0x7060302010209,dC 0x7060302010207,dC 0x2010214,dC 0x1c,dC 0x7030102010309,dC 0x1d,dC 0x7030102010307,dC 0x1e,dC 0x7030202010307,dC 0x7030402010309,dC 0x7030402010307,dC 0x1f,dC 0x7030302010309,dC 0x20,dC 0x7030302010307,dC 0x703030201030f,dC 0x2010309,dC 0x2010307,dC 0x201030f,dC 0x5020207050202010307,dC 0x706010201030f,dC 0x7050202010307,dC 0x2010319,dC 0x7050202010309,dC 0x21,dC 0x2010310,dC 0x2010311,dC 0x7050402010309,dC 0x7050402010307,dC 0x7060102010309,dC 0x7060102010307,dC 0x7050206010101,dC 0x2010316,dC 0x706030201030f,dC 0x7060302010309,dC 0x201031b,dC 0x7060302010307,dC 0x22,dC 0x3010202010309,dC 0x3010202010307,dC 0x2010212,dC 0x3010203020402010307,dC 0x2010303010309,dC 0x2010303010307,dC 0x3020402010307,dC 0x5020202010309,dC 0x5020202010307,dC 0x7020406010207,dC 0x6020402010307,dC 0x2010314,dC 0x3010103010307,dC 0x3010103010309,dC 0x3010307,dC 0x7020203010107,dC 0x702020301010f,dC 0x3010103010407,dC 0x3010407,dC 0x3010109,dC 0x3010107,dC 0x301010f,dC 0x5020207050203010107,dC 0x706010301010f,dC 0x7050202010101,dC 0x7050203010107,dC 0x3010119,dC 0x7050203010109,dC 0x3010111,dC 0x3010110,dC 0x7050403010109,dC 0x7050403010107,dC 0x7060103010109,dC 0x7060103010107,dC 0x5020309,dC 0x3010116,dC 0x7060302010101,dC 0x7060303010109,dC 0x301011b,dC 0x7060303010107,dC 0x23,dC 0x3010203010107,dC 0x24,dC 0x5020203010109,dC 0x5020203010107,dC 0x3010105020309,dC 0x3010105020307,dC 0x3010114,dC 0x3010203010307,dC 0x3010203010407,dC 0x3010203010409,dC 0x3010209,dC 0x3010207,dC 0x301020f,dC 0x5020205010203010207,dC 0x401020a,dC 0x19,dC 0x3010211,dC 0x3010210,dC 0x5010203010207,dC 0x705010301020f,dC 0x3010205010309,dC 0x3010205010307,dC 0x3010219,dC 0x301041b,dC 0x3010214,dC 0x7030306010101,dC 0x3010207040306010107,dC 0x1b,dC 0x3010206010107,dC 0x401011b,dC 0x3010206010109,dC 0x301021b,dC 0x8040103010206010107,dC 0x6010301,dC 0x3010206010307,dC 0x7010206030307,dC 0x3010206010409,dC 0x3010206010407,dC 0x3020203010209,dC 0x3020203010207,dC 0x3010203020407,dC 0x7020103010209,dC 0x7020103010207,dC 0x5020213,dC 0x2010218,dC 0x6030102010218,dC 0x6030402010218,dC 0x7030102010201,dC 0x7040107020103010207,dC 0x7020107040403010207,dC 0x7030402010201,dC 0x7040107020103010209,dC 0x7020403010209,dC 0x7040107020403010207,dC 0x7020407040403010207,dC 0x702040301020f,dC 0x5020203010207,dC 0x7050102010201,dC 0x5020203010209,dC 0x5030205020203010209,dC 0x5030205020203010207,dC 0x5020209,dC 0x7050205020203010207,dC 0x6040102010218,dC 0x706010301020f,dC 0x5020206050409,dC 0x5020203010206050407,dC 0x3010205020309,dC 0x3010205020307,dC 0x6020203010207,dC 0x7060102010201,dC 0x3010206020407,dC 0x7010303020101,dC 0x3010203010309,dC 0x3010207010304030107,dC 0x3020101,dC 0x7040103010209,dC 0x3010204030107,dC 0x5030203010209,dC 0x5030203010207,dC 0x3010205030307,dC 0x3010205030309,dC 0x6020101,dC 0x3010206030107,dC 0x7010306020301,dC 0x3010207010306030307,dC 0x6020301,dC 0x3010207020206030307,dC 0x7050206020301,dC 0x7050203010206030307,dC 0x3010206030307,dC 0x7040103010207,dC 0x704010301020f,dC 0x7040403010207,dC 0x7020203010207,dC 0x7020207040103010207,dC 0x25,dC 0x7060203010207,dC 0x7050203010207,dC 0x7050402010201,dC 0x7050403010209,dC 0x7050403010207,dC 0x3010216,dC 0x7060103010207,dC 0x7060103010209,dC 0x7060403010207,dC 0x7060303010209,dC 0x7060303010207,dC 0x7010306030101,dC 0x6030101,dC 0x6040103010207,dC 0x6030301,dC 0x3010206040307,dC 0x7010106050201,dC 0x6050201,dC 0x6050209,dC 0x6050203010207,dC 0x6050401,dC 0x6050409,dC 0x3010206050407,dC 0x7020203010307,dC 0x3010309,dC 0x301030f,dC 0x7050203010307,dC 0x5020207050203010307,dC 0x7050202010301,dC 0x7050203010309,dC 0x3010319,dC 0x3010311,dC 0x7050403010309,dC 0x7050403010307,dC 0x7060103010309,dC 0x7060103010307,dC 0x7060303010307,dC 0x3010316,dC 0x7060302010301,dC 0x706030301030f,dC 0x301031b,dC 0x7060303010309,dC 0x3010403010307,dC 0x3010403010309,dC 0x5010203010307,dC 0x5020205010203010307,dC 0x5010203010309,dC 0x3010305010309,dC 0x3010305010307,dC 0x7010306030307,dC 0x6010103010307,dC 0x3010305020309,dC 0x6010403010307,dC 0x6010403010309,dC 0x5020203010309,dC 0x5020203010307,dC 0x3010305020307,dC 0x3010314,dC 0x7020203010407,dC 0x3010409,dC 0x301040f,dC 0x5020207050203010407,dC 0x7050202010401,dC 0x7050203010407,dC 0x7050203010409,dC 0x3010419,dC 0x3010411,dC 0x3010410,dC 0x7050403010409,dC 0x7050403010407,dC 0x7060103010409,dC 0x7060103010407,dC 0x7060303010407,dC 0x3010416,dC 0x7060302010401,dC 0x7060303010409,dC 0x706030301040f,dC 0x3020203010407,dC 0x3010403020407,dC 0x5020203010409,dC 0x5020203010407,dC 0x5030205020203010407,dC 0x3010405020309,dC 0x3010405020307,dC 0x5030203010407,dC 0x3010405030307,dC 0x3010414,dC 0x3010101,dC 0x7020204010107,dC 0x702020401010f,dC 0x7020203010101,dC 0x7030204010107,dC 0x403011b,dC 0x7020303010101,dC 0x7030304010107,dC 0x4010107,dC 0x3010401,dC 0x7020203010401,dC 0x7030204010407,dC 0x4010407,dC 0x7,dC 0xf,dC 0x5010207,dC 0x5010205010307,dC 0x6010216,dC 0x10,dC 0x11,dC 0x5020205010207,dC 0x601010f,dC 0x26,dC 0x2010119,dC 0x8010105020205010207,dC 0x2010111,dC 0x8010405020205010207,dC 0x5020205010209,dC 0x5020101,dC 0x5020207030405010207,dC 0x201010f,dC 0x6020206010216,dC 0x5010119,dC 0x5020207060105010207,dC 0x704020601010f,dC 0x6050101,dC 0x6050301,dC 0x5020207060305010207,dC 0x8060105020205010207,dC 0x7020405010207,dC 0x7030105010207,dC 0x7030405010209,dC 0x7030405010207,dC 0x5010209,dC 0x7060105010207,dC 0x7060105010209,dC 0x7060305010209,dC 0x7060305010207,dC 0x601040f,dC 0x7020205010307,dC 0x7030205010307,dC 0x7020205010301,dC 0x7030205010309,dC 0x7020305010301,dC 0x7030305010309,dC 0x7030305010307,dC 0x5010309,dC 0x5010307,dC 0x7060105010309,dC 0x7060105010307,dC 0x5010419,dC 0x7060305010307,dC 0x6010316,dC 0x7060305010301,dC 0x7060305010309,dC 0x6050405010307,dC 0x7020206010107,dC 0x702020601010f,dC 0x7060105010301,dC 0x4030102,dC 0x7030206010107,dC 0x7020206010101,dC 0x7030206010109,dC 0x7020306010101,dC 0x7030306010109,dC 0x7030306010107,dC 0x703030601010f,dC 0x6010109,dC 0x7040206010107,dC 0x3020108,dC 0x6050104010211,dC 0x6010114,dC 0x7040306010107,dC 0x4010416,dC 0x6010107,dC 0x7050206010107,dC 0x5020207050206010107,dC 0x7050206010109,dC 0x6010106010407,dC 0x6010407,dC 0x6010206010107,dC 0x6020216,dC 0x5020206010109,dC 0x5020206010107,dC 0x5030205020209,dC 0x6020316,dC 0x6010105020309,dC 0x6010105020307,dC 0x5030209,dC 0x5030309,dC 0x6030109,dC 0x6010106030407,dC 0x7040306030409,dC 0x6030409,dC 0x6010201,dC 0x6010207,dC 0x601020f,dC 0x7020406010209,dC 0x7030106010207,dC 0x7030406010209,dC 0x7030406010207,dC 0x7050406010201,dC 0x7050406010207,dC 0x7020206010307,dC 0x702020601030f,dC 0x7020206010301,dC 0x7030206010307,dC 0x5030116,dC 0x7020306010301,dC 0x7030306010309,dC 0x7030306010307,dC 0x6010309,dC 0x6010307,dC 0x6010406010307,dC 0x7020206010407,dC 0x7030206010407,dC 0x7020206010401,dC 0x7030206010409,dC 0x7030306010407,dC 0x6010409,dC 0x7050206010407,dC 0x7050206010401,dC 0x7050206010409,dC 0x702030601040f,dC 0x7050306010401,dC 0x5020206010409,dC 0x5020206010407,dC 0x6010405020309,dC 0x6010405020307,dC 0x7010103020209,dC 0x7010103020207,dC 0x7010403020207,dC 0x3020203020407,dC 0x5020203020207,dC 0x302020f,dC 0x5020301,dC 0x5020207050403020207,dC 0x706010302020f,dC 0x3020211,dC 0x7020206030307,dC 0x3020206020407,dC 0x3020216,dC 0x3020209,dC 0x3020207,dC 0x7010105020201,dC 0x701010302020f,dC 0x7010405020201,dC 0x6010404020218,dC 0x5020201,dC 0x7050203020207,dC 0x7040105020201,dC 0x705010302020f,dC 0x3020210,dC 0x7060105020201,dC 0x6050104020218,dC 0x3020219,dC 0x7050403020209,dC 0x7050403020207,dC 0x302021b,dC 0x7060103020209,dC 0x7060103020207,dC 0x7010206020401,dC 0x6010205020418,dC 0x7010306020401,dC 0x7060303020209,dC 0x7060303020207,dC 0x7040306020401,dC 0x3020214,dC 0x27,dC 0x7010203020409,dC 0x7010203020407,dC 0x7010303020409,dC 0x7010303020407,dC 0x701030302040f,dC 0x3020409,dC 0x3020407,dC 0x302040f,dC 0x5020207050203020407,dC 0x706010302040f,dC 0x7050203020407,dC 0x3020419,dC 0x7050203020409,dC 0x3020411,dC 0x7050403020409,dC 0x7050403020407,dC 0x3020410,dC 0x6050304020318,dC 0x7060103020409,dC 0x7060103020407,dC 0x7050206020101,dC 0x6020401,dC 0x5020207060303020407,dC 0x7060303020409,dC 0x302041b,dC 0x7060303020407,dC 0x706030302040f,dC 0x5020203020409,dC 0x5020203020407,dC 0x3020414,dC 0x3020416,dC 0x3010201,dC 0x2010409,dC 0x3010301,dC 0x7010304020407,dC 0x3020201,dC 0x3020309,dC 0x3020301,dC 0x7030304020407,dC 0x4020407,dC 0x5020207,dC 0x5010101,dC 0x7020205010101,dC 0x703020201010f,dC 0x703030201010f,dC 0x7010105020209,dC 0x7010105020207,dC 0x5010401,dC 0x201040f,dC 0x7010405020207,dC 0x5020206020409,dC 0x5020206020407,dC 0x602040f,dC 0x5020207050206020407,dC 0x5030205020207,dC 0x602010f,dC 0x603010f,dC 0x7010205020101,dC 0x701020302010f,dC 0x6010204020118,dC 0x701030302010f,dC 0x302010f,dC 0x7030105020209,dC 0x7030105020207,dC 0x3020111,dC 0x5020401,dC 0x302030f,dC 0x7030405020209,dC 0x7030405020207,dC 0x28,dC 0x5020206030407,dC 0x702030603040f,dC 0x7050306020401,dC 0x5020206050407,dC 0x7060105020207,dC 0x7040306050101,dC 0x5020119,dC 0x7060105020209,dC 0x704020602010f,dC 0x8040207060105020207,dC 0x705030602010f,dC 0x4020410,dC 0x7060305020209,dC 0x7060305020207,dC 0x201020e,dC 0x7020305010101,dC 0x706030201010f,dC 0x7010205020207,dC 0x7010305020209,dC 0x7010305020207,dC 0x5010406050401,dC 0x5020207010405030207,dC 0x29,dC 0x3020119,dC 0x7030105030205020207,dC 0x7030405030205020207,dC 0x7060105030205020207,dC 0x6030206020216,dC 0x5030119,dC 0x7060105020205030207,dC 0x5030419,dC 0x5020207060305030207,dC 0x7010305020101,dC 0x706030302010f,dC 0x701040302020f,dC 0x7030205020207,dC 0x8030205020206050407,dC 0x7030305020209,dC 0x7030305020207,dC 0x5020406050401,dC 0x5020206030109,dC 0x5020206030107,dC 0x7050205020206030107,dC 0x5020206030409,dC 0x4030110,dC 0x8060105020206050407,dC 0x7030206050101,dC 0x5040118,dC 0x5020307,dC 0x6030105020309,dC 0x6030105020307,dC 0x603040f,dC 0x6030405020309,dC 0x6030405020307,dC 0x705030603040f,dC 0x6020209,dC 0x6020207,dC 0x7010106020209,dC 0x7010106020207,dC 0x7010406020207,dC 0x7030106020209,dC 0x7030106020207,dC 0x7030406020209,dC 0x7030406020207,dC 0x7010206020407,dC 0x7010306020409,dC 0x7010306020407,dC 0x701030602040f,dC 0x6020201,dC 0x7030206020407,dC 0x7010206020301,dC 0x6010205020318,dC 0x7030306020409,dC 0x7030306020407,dC 0x6040205020318,dC 0x703030602040f,dC 0x6020409,dC 0x6020407,dC 0x5020419,dC 0x7050206020407,dC 0x7050206020409,dC 0x6020406030407,dC 0x7010203020101,dC 0x7010204030107,dC 0x701020403010f,dC 0x8040107010203020101,dC 0x4010114,dC 0x7010304030107,dC 0x4030107,dC 0x403010f,dC 0x7020204030107,dC 0x702020403010f,dC 0x7010203020401,dC 0x7010204030407,dC 0x701020403040f,dC 0x3020401,dC 0x7020204030407,dC 0x702020403040f,dC 0x4030407,dC 0x5030207,dC 0x7010105030207,dC 0x7010405030209,dC 0x7010405030207,dC 0x7020405030209,dC 0x7020405030207,dC 0x5030205030307,dC 0x6030216,dC 0x5030206050407,dC 0x7060105030207,dC 0x7060105030209,dC 0x7060305030209,dC 0x7060305030207,dC 0x7010205030309,dC 0x7010205030307,dC 0x7010305030309,dC 0x7010305030307,dC 0x7020205030307,dC 0x5030307,dC 0x7060105030309,dC 0x7060105030307,dC 0x6030316,dC 0x7060305020301,dC 0x7060305030307,dC 0x7060305030309,dC 0x7010206030109,dC 0x7010206030107,dC 0x7010306030109,dC 0x7010306030107,dC 0x701030603010f,dC 0x6030107,dC 0x7020206030107,dC 0x702020603010f,dC 0x7060105020301,dC 0x7050206030107,dC 0x7050206030109,dC 0x6030106030407,dC 0x6030407,dC 0x6030206030107,dC 0x6030207,dC 0x603020f,dC 0x7010106030207,dC 0x7010406030209,dC 0x7010406030207,dC 0x7020406030209,dC 0x7020406030207,dC 0x701020603030f,dC 0x7010306030309,dC 0x702020603030f,dC 0x7020206030309,dC 0x6030309,dC 0x6030307,dC 0x7050206030307,dC 0x6030406030307,dC 0x7010206030407,dC 0x7010306030407,dC 0x7020206030407,dC 0x7040206030407,dC 0x7040306030407,dC 0x7030306020401,dC 0x704030603040f,dC 0x2a,dC 0x7010106030407,dC 0x7040307010106030407,dC 0x7020407040306030407,dC 0x7020406030407,dC 0x2b,dC 0x5030111,dC 0x7050206020401,dC 0x7050206030407,dC 0x7050206030409,dC 0x7010205030301,dC 0x401020f,dC 0x7010205040307,dC 0x7010305040307,dC 0x5010109,dC 0x5030301,dC 0x7020205040307,dC 0x7020205030301,dC 0x403020f,dC 0x7030205040307,dC 0x7030305040307,dC 0x5040307,dC 0x7010206030101,dC 0x6010209,dC 0x7010206040107,dC 0x7010306040107,dC 0x4010316,dC 0x6040107,dC 0x604010f,dC 0x7020206040107,dC 0x702020604010f,dC 0x7020206030101,dC 0x6030209,dC 0x7030206040107,dC 0x7030306040107,dC 0x4030316,dC 0x7010206040307,dC 0x7010206030301,dC 0x701020604030f,dC 0x7010306040307,dC 0x7020206040307,dC 0x702020604030f,dC 0x7020206030301,dC 0x7030206040307,dC 0x4030114,dC 0x7030306040307,dC 0x6040307,dC 0x6050207,dC 0x7010106050209,dC 0x7010106050207,dC 0x7010406050209,dC 0x7010406050207,dC 0x7020406050209,dC 0x7020406050207,dC 0x7030106050209,dC 0x7030106050207,dC 0x7030406050209,dC 0x7030406050207,dC 0x6050407]
def ptopP : List (Nat × Nat) := [(68,70),(57,58),(69,71),(25,27),(24,28),(76,78),(84,86),(64,96),(25,57),(66,67),(24,27),(25,29),(64,70),(66,96),(3,67),(19,27),(16,28),(11,27),(8,28),(28,56),(66,70),(69,85),(28,84),(20,92),(32,96),(11,75),(84,92),(66,98),(25,28),(84,85),(12,28),(81,85),(26,27),(69,97),(56,57),(58,59),(69,70),(74,104),(82,112),(30,56),(27,41),(30,58),(2,96),(3,97),(49,57),(41,57),(58,62),(68,100),(6,70),(36,100),(69,101),(35,67),(88,92),(76,92),(74,75),(73,75),(72,104),(33,97),(21,29),(25,31),(24,29),(64,67),(21,85),(0,98),(65,67),(68,71),(23,85),(1,67),(32,98),(51,59),(0,96),(77,109),(26,31),(66,71),(56,61),(37,101),(65,96),(84,100),(84,116),(2,67),(66,83),(65,97),(6,86),(22,86),(14,78),(89,92),(6,71),(72,78),(26,28),(81,112),(34,98),(90,92),(56,60),(68,96),(7,67),(66,78),(9,27),(74,78),(3,27),(9,57),(19,67),(74,91),(20,28),(89,93),(64,97),(27,90),(28,88),(52,60),(76,108),(77,79),(22,30),(74,106),(14,30),(7,70),(8,104),(2,70),(56,120),(20,85),(33,96),(44,60),(26,30),(82,114),(10,96),(24,60),(82,83),(13,28),(90,91)]
noncomputable def ptopK : List CutV := ptopC.map (mkCut ptopZ)
theorem ptopW : ∀ c ∈ ptopK, CutP ptopR ptopT c := cutsGood ptopY (by decide +kernel)
theorem ptopQ : ptopP.all (sepOK ptopT) = true := by decide +kernel
def ptopD3 : List StD := []
theorem ptopI3 : LevelN ptopR ptopT 3 ptopD3 := by intro s h; cases h
set_option maxHeartbeats 0 in
noncomputable def ptopD4 : List StD := [
mkSt [w45,w46,w1,w7,w28] 0x259a1d800000c7c186810003c740500480,
mkSt [w45,w0,w41,w7,w28] 0x1d9a1d800007c0068100c3c540500400,
mkSt [w2,w46,w41,w7,w28] 0x259a1d800000c54186810003c740500480,
mkSt [w49,w1,w3,w20,w14] 0x2e9e61c180008181494447c340054045100580]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ptopC4x0 : levelOK ptopT ptopK ptopP 3 (ptopD3.map Prod.fst) ((ptopD4.drop (0*64)).take 64) = true := by decide +kernel
theorem ptopI4 : LevelN ptopR ptopT 4 ptopD4 := levelStep ptopB ptopW ptopQ ptopI3 (chunks 64 ptopD4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact ptopC4x0
  ))
set_option maxHeartbeats 0 in
noncomputable def ptopD5 : List StD := [
mkSt [w0,w17,w8,w15,w7,w4] 0x2b26ea40021dddc0c0f80c74042c38002450683d00600,
mkSt [w0,w8,w1,w20,w7,w4] 0x2721dec0002a61c03894500074682c0c243c540500600,
mkSt [w73,w0,w1,w3,w23,w4] 0x25de21ea5e199d987c006844742c0c3c540500500,
mkSt [w0,w8,w1,w47,w7,w4] 0x2b662300242ea60038b050007468c02c0c243c540500680,
mkSt [w11,w0,w27,w3,w23,w4] 0x25de8dd65d421d945c0c0054747c04082c4426d00501,
mkSt [w11,w0,w8,w1,w23,w4] 0x268d999655821d945c0c0074547c3c082c0426d00501,
mkSt [w11,w8,w1,w7,w13,w4] 0x3733b702c02a65c0682c0c10387408d83c340024540500700,
mkSt [w6,w0,w480,w8,w5,w4] 0x33b3726aea5e1ddd483c20bc2c683400546050241c0d00700,
mkSt [w0,w481,w1,w3,w23,w4] 0x3266225de5eea61c387c00546874f82c1c3c440500600,
mkSt [w52,w0,w27,w3,w23,w4] 0x2e67626f262ea61c681cf80854047000742c3844e900680,
mkSt [w52,w0,w8,w1,w23,w4] 0x2f66222f262ea61c681cf8083c547000742c38e80500680,
mkSt [w69,w2,w27,w3,w23,w4] 0xe4a6104bdcd82d4981c68381c78047c00541070600c742c3c4540800,
mkSt [w69,w2,w8,w1,w23,w4] 0x3667f3fb672eaf1c54381c787c00681070600c742c3c4500780,
mkSt [w2,w0,w17,w8,w23,w4] 0x16e59d6d62d1c5251730f8447c0c380054687074603c2c082e908701,
mkSt [w2,w17,w8,w7,w13,w4] 0x232b2e999a61ddd8f82c0c443874683400603c2500600,
mkSt [w2,w0,w17,w7,w85,w4] 0x22aa7672ea6199d844c0540068380474340c603c2500680,
mkSt [w45,w0,w1,w3,w7,w28] 0x3372216ea6001c00d4007c9c4868440c78103c740500680,
mkSt [w2,w46,w1,w3,w7,w28] 0x372a21aea60018000c347c184868984410003c740500680,
mkSt [w2,w0,w41,w3,w7,w28] 0x337222ea5a0018009800447c9c6834540c103c740500680,
mkSt [w45,w46,w35,w1,w5,w4] 0x81279015071a7185944902860b07c4c1874a03c0c2c38441c68001033148801,
mkSt [w45,w0,w35,w41,w5,w4] 0x107b90042daf42d4f41c6068b04c40f964440c2c541c10383c0033140801,
mkSt [w2,w46,w35,w41,w5,w4] 0x1697ac99735cc5a92838b0544c1838743c082d301c0060681033108781,
mkSt [w6,w0,w218,w8,w5,w126] 0x23b63672ea61d9983c20c0bc2c5838340050241c0c6100700,
mkSt [w45,w6,w46,w1,w5,w28] 0x3a3b73595aea61d8847cb81874883c2c0c204468100100700,
mkSt [w45,w6,w0,w41,w5,w28] 0x3fbf2f01402261c0bc68b07cb84088802c3c2054100c0100780,
mkSt [w2,w6,w46,w41,w5,w28] 0x3a3b736d6ea661d88454b80c18883c2c08207468100100700,
mkSt [w49,w1,w3,w20,w7,w4] 0x3b72222ea619dd98c03808681494447c043c3400545100700,
mkSt [w49,w1,w3,w15,w14,w4] 0x3b6df2ea61c0000038f81874681494443c003454045100700,
mkSt [w29,w0,w1,w3,w20,w14] 0x11821ee4358862d283801c181434307da42508443c58940400541140880,
mkSt [w2,w0,w219,w20,w7,w4] 0x28319ae6a5a0dc1408540c7cc0243c1004002c6826d00601,
mkSt [w10,w2,w49,w1,w3,w14] 0x3fb7332ea6001c001814545008443c0c9400786810f83500780,
mkSt [w10,w65,w0,w1,w3,w14] 0x3b71ddc002ea61c0181444741c98945054003410240500700,
mkSt [w10,w2,w0,w1,w66,w14] 0x3fb372c002a2260018005054687494f8144c0c3c34240500780,
mkSt [w222,w6,w61,w0,w5,w4] 0x33b6f2c2801e61c050bc206834885480103c1c240c0100700]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ptopC5x0 : levelOK ptopT ptopK ptopP 4 (ptopD4.map Prod.fst) ((ptopD5.drop (0*64)).take 64) = true := by decide +kernel
theorem ptopI5 : LevelN ptopR ptopT 5 ptopD5 := levelStep ptopB ptopW ptopQ ptopI4 (chunks 64 ptopD5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact ptopC5x0
  ))
set_option maxHeartbeats 0 in
noncomputable def ptopD6p0 : List StD := [
mkSt [w99,w2,w0,w1,w3,w7,w4] 0x39ee839e84210771ced62d4941c68441c2c3800989450243c54340c041140800,
mkSt [w216,w2,w6,w0,w3,w5,w58] 0x4d53945488210779dcf62d5241c6c50b83488100464b044580c803c202c54082540980,
mkSt [w2,w6,w51,w0,w463,w5,w4] 0x45d16c1af639ab62dab4290942820b83854501c0888102428043c6c0c802d40880,
mkSt [w2,w0,w1,w3,w156,w7,w4] 0x4a02da49a79271a61261661048b41038606894547c48400c24103c340444002c14948801,
mkSt [w2,w0,w1,w3,w158,w7,w4] 0x62249c61c81879c69a2da69048b4103860689454500c48400824103c344404002c1ed48881,
mkSt [w0,w8,w1,w15,w7,w4] 0x1acdeb5aea175e257ac8f8c074682c00240c3c3804545026d08681,
mkSt [w0,w35,w1,w3,w15,w7,w4] 0x41ee421c739d0d62d0750d28380f8c0746000247c2c546838043410443c01d40801,
mkSt [w0,w9,w1,w3,w20,w7,w4] 0x53dc0420ea680ac5d4a4535043038089530240c7c546810042c3c004427908781,
mkSt [w6,w0,w17,w8,w5,w15,w4] 0x3ebb72a22ae66a60000000c01cf87444c82c683824503c20000d00780,
mkSt [w6,w0,w8,w1,w5,w20,w4] 0x3eeebae66e772ea5e01ddc38d85074c8685408002c243c44200d00780,
mkSt [w103,w6,w0,w8,w1,w5,w4] 0x49f2749d183dcc6b18c5a92841c2050bc6854340c38c8d874082c3c44241c0140900,
mkSt [w39,w6,w0,w17,w8,w5,w4] 0x329354a3483d4d735ad62d2a4a0f854b044bc2c340c382068740934501c24603c0140a00,
mkSt [w39,w10,w6,w0,w8,w1,w4] 0x41ef8c1ee739cd62d4939ce839c5068540038e138bc6c74202c3c440c1c2540880,
mkSt [w54,w2,w6,w0,w8,w5,w4] 0x310c8c10e7a1cd62d6b3a50739cc0bc340c381c7408b0446860002054243d40880,
mkSt [w73,w37,w0,w1,w3,w5,w4] 0x3a7afa7726e92aaa22621c207cbc680c4474082c3c1c54000500700,
mkSt [w11,w6,w0,w8,w62,w5,w4] 0x460a244a7539cc6998c5a92839820688850340c64c824547c083c442c1c002a940881,
mkSt [w11,w6,w0,w9,w79,w5,w4] 0x493282a07525ec731ac5a92839820b0801034280c38c854247c08042c3c001c2a940901,
mkSt [w54,w11,w6,w0,w8,w5,w4] 0x4d528b9488210f729ac4cd4941c20885034381c7408b044680cd82c243cc8540140980,
mkSt [w0,w9,w1,w3,w47,w7,w4] 0x5bdc04a50b680ac2d4a45b52438380895300c7c546810c0042c3c004427908781,
mkSt [w6,w0,w8,w1,w5,w47,w4] 0x463053de94b52c62d493a0a739c601cb11c887d3068540800c0c82c3c440d40880,
mkSt [w11,w0,w9,w1,w3,w23,w4] 0x29df4df72ed69d6421d814601c040c100054747c3c082c4426d00681,
mkSt [w11,w37,w0,w27,w3,w5,w4] 0x3a77125ea5ed2c2c2a61d820b45c0c1c54747c0804c82c440002d00701,
mkSt [w11,w37,w0,w8,w1,w5,w4] 0x3712221e9e2d02ec2a61d8205c0c1c74547c083cc82c040002d00681,
mkSt [w22,w11,w0,w27,w3,w5,w4] 0x27a76572f102e8ea26021c445c2cc8741c0c0828543024200002d00701,
mkSt [w22,w11,w0,w8,w1,w5,w4] 0x2609725cf63dcd62d4a4250841c682c5438c8d8741c0c083c302824200140800,
mkSt [w11,w9,w1,w3,w7,w13,w4] 0xab6d06820c00000596b14580a24800600c5c4c2c00547424047c3c08442780dd10682,
mkSt [w11,w0,w8,w1,w5,w7,w4] 0x460f631cb5ad6d6958b520a95a000601c9450685438d8740cc0342c3c240540880,
mkSt [w11,w0,w35,w1,w3,w5,w4] 0x414f8354b5ac07628eb0194941c60b45cb04c045474087c1d303c4410000dd40801,
mkSt [w19,w11,w0,w8,w1,w5,w4] 0x45f1745d063dcd62d4a4250841c20506854381cd874340c082c3c0424c80140880,
mkSt [w11,w6,w8,w1,w5,w13,w4] 0x52728c60e73dcd681ad6256a4a050601c691d38440c38bcd874082cc03c5484240140a00,
mkSt [w55,w11,w6,w8,w1,w5,w4] 0x4d524c5288210f734e762d4941c20b088343930d85084685400742c1c3c440c2540980,
mkSt [w11,w6,w0,w27,w8,w5,w4] 0x3bfb4972712ae828260e1c44205c2c340c1c74083c545024c80002d00781,
mkSt [w38,w11,w6,w0,w8,w5,w4] 0x4951835487a10e6b18c4ad4949c20887c34381cd8b0546800242cc8440c743d40900,
mkSt [w11,w6,w0,w17,w8,w5,w4] 0x4a7274a0f53dcc6b18c5a9244a14820b0442c68340c381c74085460503c24c80140980,
mkSt [w165,w11,w6,w0,w8,w5,w4] 0x4e4b4ae2f821ee69ce762d4941c20d410340c38c86938547c18743c442c24001d40980,
mkSt [w26,w6,w0,w17,w8,w5,w4] 0x2a2a4aa0e7b92c6b18c5a90941cf844bc2c340c60203c7400385068241c0940880,
mkSt [w52,w0,w9,w1,w3,w23,w4] 0x2d298212f6b9cb6a50c5a92801c6860041c10f808543c702c74003844e940800,
mkSt [w69,w2,w9,w1,w3,w23,w4] 0x3d4a4a5507c6307b92d62d4941c9c381c78047c005468107074602c0c3c4540880,
mkSt [w2,w0,w27,w3,w23,w4] 0x70c9535ebc969954470609cd6e8f868547c440474700c2c3c7800602e826c2e005118704,
mkSt [w38,w2,w0,w3,w23,w4] 0xf2ebb8d2e965ca5a69ba994f8c09c78543c747c38000c446810042ec26d10782,
mkSt [w2,w0,w8,w1,w23,w4] 0x60a9530305969d5447264ac0708f87c3c74702c4468540c006026c2e42e005118604,
mkSt [w2,w0,w35,w1,w3,w23,w4] 0xe34b28a34c00b283a2baa90c80811c40f85438443c9c1c042c74106078682e005110702,
mkSt [w104,w2,w0,w1,w3,w23,w4] 0x2e66226de619b19aea61d878f80054682c74389c3c440500600,
mkSt [w2,w0,w48,w1,w3,w23,w4] 0x32deaaf72ea25e2199d998380054689c7c44740c3c10780500680,
mkSt [w75,w2,w0,w1,w3,w23,w4] 0x2a66225ea5f530ec2a61d86078700c443c2c047400687c5405100681,
mkSt [w2,w37,w0,w17,w8,w5,w4] 0x5a25925a079c55e68401a69859549038f8447c840c381c54687008603c742c20002f548881,
mkSt [w22,w2,w0,w17,w8,w5,w4] 0x26095a5f07356c4a96a4250841cf844bc2c3868741c0c0830603c24200140800,
mkSt [w2,w0,w41,w3,w5,w161,w4] 0x41f28c1ee6b58a52d4a425094201cf80cbc68b044b82c2474380020543c300540900,
mkSt [w104,w10,w2,w0,w1,w3,w4] 0x37b666622272ea6000000068443898942c243c541c3004000d00700,
mkSt [w2,w8,w1,w7,w13,w4] 0x3580d552a54f1ac07c747252c940c54382c08d83c744424f868603478000dc05550802,
mkSt [w2,w35,w1,w3,w7,w13,w4] 0x33fb6aa66772c2a521c818f81c543850443c2c4c04746010786805500781,
mkSt [w2,w0,w17,w8,w5,w7,w4] 0x3d507b8c94b58f59569520a84a01cf800b0442c3868740c543450603c2540800,
mkSt [w2,w0,w8,w1,w7,w85,w4] 0x25cc83d8e6b16e5294a49ce839c6494f8440ca02c38d874343c0050602540800,
mkSt [w10,w2,w0,w8,w1,w7,w4] 0x2b6a221dddf296c02a61d03c60040094442c2468340c545001500681,
mkSt [w2,w0,w1,w3,w7,w28,w4] 0x3266ede222eaa5e1999d9838547c00684474100c3c780500600,
mkSt [w2,w0,w1,w3,w7,w28] 0x4078919b346d9d1e66b56992e48f8989c7c3c742c0c544404681078340026c2e005150803,
mkSt [w45,w0,w35,w1,w3,w5,w4] 0x44644c1e80010c7352862d4941460b0784c48f874443c0d642c101c38680033140881,
mkSt [w2,w46,w35,w1,w3,w5,w4] 0x60629289460921281e72069859449038b07c4c48183930443c082c741c0060681033148881,
mkSt [w2,w0,w35,w41,w3,w5,w4] 0x60c2128a068511a79c51e69859449038b0447c4c0c3930543c082c60741c68001033148881,
mkSt [w10,w2,w0,w35,w1,w3,w4] 0x45d1529497a5507b9496b16a4a054ac44683898940c1130603c741c787c0140880,
mkSt [w2,w0,w1,w3,w7,w171,w4] 0x76d6d6a14a5358c5a14749d07603854100068244474347c0c3c047833508701,
mkSt [w19,w2,w0,w17,w8,w5,w4] 0x322c5b2117b96d6296a4250841cf844bc2c381c6874340c0850603c24200140880,
mkSt [w105,w6,w0,w8,w1,w5,w4] 0x52b49d27254a4b7b9ac5a92841c642054503c1034141830381cd87408442c602400c940a80,
mkSt [w81,w6,w0,w8,w1,w5,w4] 0x29ea729d183dcc6b18c5a92841cc0bc6854340c381cd874083c446024200140880]
set_option maxHeartbeats 0 in
noncomputable def ptopD6p1 : List StD := [
mkSt [w2,w6,w17,w8,w5,w13,w4] 0x2d728c1e8439ac6158c5a54941c1cf82d38b0440c38bc7468085084603c240140900,
mkSt [w10,w2,w6,w8,w1,w13,w4] 0x4a728ca294a53093dc96c96a4a03c2044e4d874381d1d380c8468546024bc500140980,
mkSt [w55,w2,w6,w17,w8,w5,w4] 0x320c4b1e87210d61d2752d4941cf84434381c842c68007460503c200c2540800,
mkSt [w82,w6,w0,w8,w1,w5,w4] 0x29ea729d183dcc6b18c5a92841cc0bc6854340c381cd874083c446024200140880,
mkSt [w2,w83,w0,w8,w1,w5,w4] 0x29ea729d183dcc6b18c5a92841cc0bc6854340c381cd874083c446024200140880,
mkSt [w2,w6,w0,w8,w1,w84,w4] 0x29ea729d183dcc6b18c5a92841cc4bc6854340c381cd874083c446024200140880,
mkSt [w2,w6,w0,w17,w163,w5,w4] 0x51651052079c4d031a60c31651340e3078c0bc6c00381c5468240c74603c18203b148801,
mkSt [w2,w6,w0,w8,w464,w5,w4] 0x29ea729d183dcc6b18c5a92841cc0bc6854340c381cd874083c446024200140880,
mkSt [w164,w2,w6,w0,w17,w5,w4] 0x2a6a3a2f6632a59aea61d8846c60f820682c0c74383c24501d00700,
mkSt [w2,w6,w0,w8,w1,w5,w126] 0x2e6a92a307b9cb6b18c5a92841c6444d4c0bc2c340c381cd8740854502460200140980,
mkSt [w217,w2,w6,w0,w8,w1,w5] 0x39d19ca307bdee6b18b3a92839cbc5c54340c1cd8740864f8c0383c442420006140980,
mkSt [w6,w0,w17,w218,w8,w5,w4] 0x3e2f83d487b9ab62d6b31cc6318f860204468bc2c74e83c34002438501c0d40880,
mkSt [w137,w6,w0,w17,w8,w5,w4] 0x42508c1f2539cc6b18c5a90941cf85c20782c340c381c3c740858502460c80140900,
mkSt [w2,w6,w0,w17,w8,w5,w126] 0x2a498a60f735aa62d6b524e8398f83cd4c0bc2c340c381c587408502460200140900,
mkSt [w217,w2,w6,w0,w17,w8,w5] 0x39d3945b07bdee6358b3a92839c44bc2c340c1c5c7408f858c038503c2420006140980,
mkSt [w2,w6,w0,w17,w5,w85,w4] 0x2ebe7ab76a731332e2a61c1c442c0c39346874085060203c240100780,
mkSt [w166,w2,w6,w0,w17,w5,w4] 0x41d24bd288a1107b8e76b24941cb034601c68f82044542c0c74c8383c50002540900,
mkSt [w2,w6,w0,w17,w167,w5,w4] 0x2a514a92f83d2c7358c5a90941cf938bc7c34180c381c687408602c243c200140900,
mkSt [w168,w2,w6,w0,w17,w5,w4] 0x2dab4c1287a10e5b4e762d4941c8434f868381cd4500025483c2c200c7540800,
mkSt [w2,w6,w0,w8,w465,w5,w4] 0x2d4b92e2f829ed735ad62d494a0b444bc2c340c381c6874085450603c24200140900,
mkSt [w466,w2,w0,w8,w1,w5,w4] 0x31ec731cd83dcd62d4a4250841cbc68543820d874340c083c44c0241c0140800,
mkSt [w2,w6,w0,w8,w467,w5,w4] 0x2e6b92e3283ded735ad62d494a03cf8d4bc2c340c381cd874085854506024200140980,
mkSt [w468,w2,w6,w0,w8,w1,w4] 0x4a318420f7bdee6b18b4210a4a03cb42c0ce4d87408bc6c205854605024001d40900,
mkSt [w2,w6,w0,w469,w8,w5,w4] 0x29ca4a9d07b92c6b18c5a90941cc0bc54340c381c68740844603c24200140800,
mkSt [w107,w6,w0,w8,w1,w5,w4] 0x4230741d153dcc6b18c5a92841d50202c54340c381cd8740850446024c80140880,
mkSt [w108,w6,w0,w8,w1,w5,w4] 0x41f2745d053dcc6b18c5a92841ce138c06854340c381cd874083c446024c80140900,
mkSt [w2,w6,w0,w470,w169,w5,w4] 0x4230641ed7358a5a94a4a50941cf82044bc2c68340c88740838503c1c240140880,
mkSt [w45,w6,w0,w1,w3,w5,w28] 0x42304bcee6b1c0300005ad49400d4bcb07cb84888443c2c78207468100c0140880,
mkSt [w2,w6,w46,w1,w3,w5,w28] 0x4651544d07ba0d2b1ac5acca4a038847cb8480c18883c2c08f844207468100140900,
mkSt [w2,w6,w0,w41,w3,w5,w28] 0x4651541ee699cc2b18c5acca4a0f8bcb0447cb80c883c2c083854207468100140900,
mkSt [w2,w6,w0,w471,w172,w5,w4] 0x46719460e7b9cb62d6b4a92941cf8682044b85040340c88802c08383c1c24100140980,
mkSt [w175,w2,w0,w1,w3,w7,w4] 0x2fafefa2220034032fa600645444c0009894503834780c10740500780,
mkSt [w12,w0,w1,w3,w20,w7,w4] 0x4b56739cc661d4959cc84a2e628389434100c04443c2c7400685443508681,
mkSt [w177,w2,w0,w1,w3,w7,w4] 0x39ee839e87350759ce862de941c68540c48380898947c243c344410040140800,
mkSt [w2,w53,w6,w0,w472,w5,w4] 0x316c5416e7b9cd62d47324c8498b8340c381c547c88100824203c2c008140800,
mkSt [w49,w1,w3,w15,w7,w4] 0xfb95aaa92d32b6a02600000f8c06814944410643c38003454045056c05510782,
mkSt [w29,w0,w1,w3,w20,w7,w4] 0x7358739cc659c0a4a925416e628c0381c34507c08443c049468541057908701,
mkSt [w110,w29,w0,w1,w3,w7,w4] 0x3f77334df738372ea641d8f860443c04c074945024341038546805500781,
mkSt [w29,w0,w1,w3,w15,w14,w4] 0x81e29270c41a41201859860e3d44903838f81800502c24443c0474341454681057948801,
mkSt [w77,w0,w1,w3,w20,w7,w4] 0x466e7bdf2941e8439086b1ca4a038680c945435a40025c1ac100804c0743c445140980,
mkSt [w2,w0,w180,w1,w3,w7,w4] 0x32e3b2f72ea66265de1ddc64c000549450447438340c10780500700,
mkSt [w473,w2,w0,w1,w3,w7,w4] 0x320c7320d63dcd63dc96b16a4a054443c380c989410247868c02c04340140800,
mkSt [w181,w2,w0,w1,w3,w7,w4] 0x320c7320d63dcd63dc96b16a4a054443c380c989410247868c02c04340140800,
mkSt [w2,w21,w0,w1,w3,w20,w7] 0x357154a302ad500454e1b0404a064540d4c500824443c10c1c42c380400786805540901,
mkSt [w2,w0,w3,w20,w7,w182,w4] 0x59c52281478841e69671a4185944d0386434540c7cc03c08944411a404682c007859d48881,
mkSt [w2,w0,w1,w3,w20,w14,w7] 0x4dad4c9e88c1ee735ce62da941c014d50945450340da424443c10c00458f8782d40980,
mkSt [w40,w2,w0,w1,w15,w7,w4] 0x3a0c5294f7a5ed62d49398c7318c0500c6008243c100454443800682c7940800,
mkSt [w2,w6,w0,w219,w5,w20,w4] 0x231441ee7350c3118c5a923100c854b07cb80cc024883c2c08802068100002d40881,
mkSt [w10,w184,w2,w0,w1,w3,w4] 0x3e0f739c8421a00000062d4940068442c74389894bc243c54301c04000d40800,
mkSt [w2,w6,w0,w64,w79,w5,w4] 0x36b736b36822622108d9d4bc608454340c7c80092c3c200025c62900682,
mkSt [w60,w2,w6,w18,w1,w5,w4] 0x42307c1ed735ab62d6a4250841c642044340c888008b8502c38541c24001140880,
mkSt [w2,w6,w0,w79,w5,w47,w4] 0x420043dee6b5c3330401a588398c0b050b8c80c60883c2c088000e4681065140801,
mkSt [w19,w11,w2,w0,w79,w5,w4] 0x49915b5906bd6e6b16a4250839c20b0046838c8547c24340c0861a41c103c0140900,
mkSt [w186,w2,w0,w1,w3,w7,w4] 0x3dcf83dcd6b9a759ced62d4969c640c547c600098941004443834089c2540800,
mkSt [w11,w2,w0,w1,w3,w7,w56] 0x41297c12e825ee130ab029282180c3c3404782c0844657824683810005405540801,
mkSt [w474,w2,w6,w189,w0,w5,w4] 0x36539362f83d2e6a1085b16a4a084f810340c381cb03c541874442c606820002540980,
mkSt [w116,w2,w0,w1,w3,w7,w4] 0x2fafefa2221f5df72ea61c6844743800989450243c54340c100500780,
mkSt [w10,w65,w6,w0,w1,w3,w4] 0x5f17b5ad28c1ed735ac5a92741dc8545048403cfc1814302420083938e06cc844607410001d40c00,
mkSt [w10,w2,w6,w0,w1,w66,w4] 0x56d5a52928c1ee6b9ac5a92741dc820503cfc1814308074083938e06cc854604c24001d40b00,
mkSt [w2,w0,w1,w3,w192,w7,w4] 0x6b1594a5084256d56506318e630bc605034546824740c10443c0480508681,
mkSt [w220,w2,w6,w0,w1,w5,w4] 0x45d183dc86a10b62ce74a92941c2050bc68348880b4540c74103c1c44002540880,
mkSt [w87,w2,w0,w1,w5,w7,w4] 0x460f5adcd6316751cea4212841c00601cb050b86874b454040c38103c442540880,
mkSt [w475,w87,w2,w6,w0,w5,w4] 0x35914c1286bdee6b12852d4941cb83474f82010b0680c8044381c503c002540880,
mkSt [w476,w87,w2,w6,w0,w5,w4] 0x4e515c16f7a10e6b1684a92941c2050bc3488d4b4780cb0687454101c443c002540980]
set_option maxHeartbeats 0 in
noncomputable def ptopD6p2 : List StD := [
mkSt [w10,w2,w6,w49,w1,w3,w4] 0x51d49ce727ba707b9ac5a92741c5450fc0ce4443c20083938e06c8460007868101d40a00,
mkSt [w40,w2,w6,w0,w5,w80,w4] 0x3dd183dc86b10b02c004a5494001c503d1c003488b4540c1068204414742540880,
mkSt [w221,w40,w2,w6,w0,w5,w4] 0x4e515c16f7a10e6b1684a92941c2050bc3488d4b4780cb0687454101c443c002540980,
mkSt [w10,w2,w49,w1,w3,w7,w4] 0x2db07b9ab6318b1148a02507000183c14545060041c989474786810003403d40801,
mkSt [w2,w49,w1,w3,w5,w14,w4] 0x17374a2783dcc6358c591283981c18b414b054b850f80074443c0c340878681001d40981,
mkSt [w10,w119,w2,w1,w3,w7,w4] 0x2fafefa2e20000372ea60068442c38009894243c54340c04501100780,
mkSt [w477,w2,w0,w1,w3,w7,w4] 0x4a3284a339460f739ee6c96a4b8c00c54688074600898941004443c389c34002540980,
mkSt [w122,w29,w0,w1,w3,w7,w4] 0x462e83dc048ccc035a261d6a4a0f8641454806074949c04003c342c44243805540881,
mkSt [w10,w29,w2,w0,w1,w3,w14] 0x460c6b16d7adcd62cca4212841c1814782c00443c0494f908100cac54683540880,
mkSt [w10,w2,w0,w1,w3,w7,w58] 0x2e0b82de84210771ced62d4941dd044902c3808989450245460340c041140800,
mkSt [w216,w2,w0,w3,w5,w7,w58] 0x4e514a60f7392769cec5a14979c0c6020b450b8901064b044580438083c2c542540980,
mkSt [w99,w2,w0,w1,w3,w7,w58] 0x320c8b2094a5287a10e6b16a4a06044902c380898945025d03c54340c041140880,
mkSt [w10,w2,w0,w1,w3,w7,w101] 0x2fefefa2221eddf72ea61dd0442c3800989450245460340c041100780,
mkSt [w52,w10,w2,w0,w1,w3,w14] 0x4a2c8420f7bd48439086b16a4a018005004940854e81074340c1424443c2cf940900,
mkSt [w2,w201,w0,w1,w3,w7,w4] 0x3e0f8be0a7b94d4c16a3a4e741c68540c483898947c0810243c34442c040140880,
mkSt [w88,w1,w3,w7,w13,w4] 0x7998dd55581e65d49a655480c6434542c0874440438604c3c7868102495148881,
mkSt [w59,w2,w1,w3,w14,w13,w4] 0x3c3a6762326eeee295081c3430181404f8443c0c4c100024546804500781,
mkSt [w40,w2,w0,w1,w7,w13,w4] 0x32aa6672ea59a1a1ddddd8c0100068745404380c3c442500600,
mkSt [w2,w0,w1,w3,w14,w7,w56] 0x35b0529e94b94d62d4900108000019064349d785468243810f8443c740540800,
mkSt [w10,w0,w88,w1,w3,w7,w4] 0x2deb82de8721075b4e762de941c6854744838089894247c3c34440c041140800,
mkSt [w10,w120,w0,w1,w3,w7,w4] 0x2fafefa2221f5df72ea61c6844743800989450243c54340c100500780,
mkSt [w10,w65,w0,w1,w3,w7,w4] 0x45ce83dc84210769ced62dc941c6068144474381c989450243c340054100540880,
mkSt [w65,w0,w1,w3,w5,w14,w4] 0x4e51541e97354c62d490200800038f81c18b400b050b8546824341410443c740540980,
mkSt [w10,w115,w0,w1,w3,w7,w4] 0x2f6faf62221edde32ea61c68443800989450243c54340c042d00700,
mkSt [w10,w2,w0,w1,w66,w7,w4] 0x49ef8c1e87210769ced62d4941c606814444c74381c98949c243c543400500540900,
mkSt [w2,w0,w1,w66,w5,w14,w4] 0x4e51541e97354c631490200800038f81c18b400b0b84c5468243414500c3c740540980,
mkSt [w10,w2,w0,w1,w3,w14,w67] 0x1212444c5853c70d1d243060328487042c7010dc1800104c54683c740c94f824145034440479c76550902,
mkSt [w10,w2,w0,w1,w3,w7,w68] 0x2fefefa2221f5df72ea61dd044743800989450245460340c100500780,
mkSt [w116,w2,w0,w1,w3,w7,w68] 0x2fafefa2221f5df72ea61c6844743800989450243c54340c100500780,
mkSt [w220,w2,w0,w1,w5,w7,w4] 0x460f5adcd6316751cea4212841c00601cb050b86874b454040c38103c442540880,
mkSt [w10,w2,w0,w1,w3,w7,w118] 0x322c8c1e94a5287210e6b16a4a1d03c447438dc989450246854600c34100540880,
mkSt [w10,w59,w2,w0,w1,w3,w14] 0x41ec6b16e7252d62d4939d0739c18142400443c4c0494f80c605468743540800,
mkSt [w90,w2,w18,w0,w5,w7,w4] 0x5693946305be400000d631494000c601c50b8d4b448246818b040543844003c10740540a80,
mkSt [w2,w18,w0,w1,w7,w210,w4] 0x6252b524e7c9d004a0f421485206064940ca0105074043800249a908601,
mkSt [w10,w2,w0,w3,w14,w7,w80] 0x460f739ac4210b59ceb5294941c68601455e84074f8985025d0443c34100540880,
mkSt [w40,w10,w2,w0,w1,w14,w7] 0x41af739ac4218002c004a929400006050687495d05405e8103c4424f83540800,
mkSt [w40,w2,w0,w5,w7,w80,w4] 0x4a728c1ee6b1885ad0b4a52a4a01469e8b0205040b874b454040c34643c10442540980,
mkSt [w221,w40,w2,w0,w5,w7,w4] 0x429354a494a53183dcd6316a4a0601cb8d40ca04824683c7c745438344400b0100540a00,
mkSt [w19,w90,w2,w18,w0,w5,w4] 0x5ab49caab5ae0f7358b4a92741c1c50b8d4b4482468b0405474340c081820443c10040140b00,
mkSt [w2,w89,w6,w18,w1,w5,w4] 0x56147cdf28c1ed735ad5b16a51c20b0b4dc343c44b85088807428042c1c0c6854241140a80,
mkSt [w478,w2,w6,w0,w203,w5,w4] 0x4e939464e7a1cd69ce762d4941cd42050b848340c8868b054401874441c3c10002540a00,
mkSt [w479,w204,w2,w6,w0,w5,w4] 0x56938ca308210f7512862d4941c2050b8340c88d4b44868b0401874541c443c10002540a80,
mkSt [w206,w2,w6,w61,w0,w5,w4] 0x2d9172dc781cef5a9c762d4e398b834606824f81c2c44540c743810203c0140880,
mkSt [w207,w2,w6,w61,w0,w5,w4] 0x82251682271e71c69461638951340e305020340c602c3c1c54440824683810c800b8148881,
mkSt [w222,w6,w18,w0,w1,w5,w4] 0x35ed8c1ee69980580004a92840050bc68d4207834888074103c441c240c0140880,
mkSt [w2,w6,w61,w0,w208,w5,w4] 0x8a97269157a281e61c698610594490486050bc2078681c000c885474802804103c186c24b8548a01,
mkSt [w209,w2,w6,w61,w0,w5,w4] 0x2a7a2a2f66329a1aea61d8b86c60f82010680c74381c50243d00700]
noncomputable def ptopD6 : List StD := ptopD6p0 ++ ptopD6p1 ++ ptopD6p2
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ptopC6x0 : levelOK ptopT ptopK ptopP 5 (ptopD5.map Prod.fst) ((ptopD6.drop (0*64)).take 64) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ptopC6x1 : levelOK ptopT ptopK ptopP 5 (ptopD5.map Prod.fst) ((ptopD6.drop (1*64)).take 64) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ptopC6x2 : levelOK ptopT ptopK ptopP 5 (ptopD5.map Prod.fst) ((ptopD6.drop (2*64)).take 64) = true := by decide +kernel
theorem ptopI6 : LevelN ptopR ptopT 6 ptopD6 := levelStep ptopB ptopW ptopQ ptopI5 (chunks 64 ptopD6 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact ptopC6x0
  · exact ptopC6x1
  · exact ptopC6x2
  ))
set_option maxHeartbeats 0 in
noncomputable def ptopD7p0 : List StD := [
mkSt [w24,w2,w51,w0,w1,w3,w5,w4] 0x1775e177b56d69460fb316c6358a5a94d5245c54504c4840383418143010281c0c04583c44002408202d40c00,
mkSt [w6,w51,w0,w9,w1,w3,w5,w4] 0x22d8c04d6098c5bdab7012d5316749ce839c205c841054807c741c04083c442c246c0c02d40881,
mkSt [w12,w6,w51,w0,w1,w3,w5,w4] 0x291a4c1184a1003e29839f17092aa114b530205c4c54501c0c00882c807428043c084424106c04140a01,
mkSt [w98,w2,w0,w1,w3,w7,w4] 0x22e189a422e19e0cd99e00ccc0c0c0ce414f964e4f4640c5450389844942c2404341c60783c681005c05805001c05401558906,
mkSt [w2,w51,w0,w1,w3,w5,w7,w4] 0x1d4b883984090e8c000c10c280000134600140a4828e004028601ca05c0c34543c500810246c9c9044042c06806404950903,
mkSt [w10,w2,w33,w0,w1,w3,w7,w4] 0x1a61859661451452a9e459442241081e01a61651240aca80078902c743808443c1034246c600c5468045006148a81,
mkSt [w2,w6,w0,w307,w1,w5,w4] 0x113260b77edd4a091f800000000890143f700064b0b454c0b86c0c388c44240800bc803c2c20781c6850746009409007d50c83,
mkSt [w2,w6,w0,w308,w1,w3,w5,w4] 0x25093e508b20f6b9ad6ad8b5ad695252941c20385468b8501c0c88242c08443c6c80100140900,
mkSt [w2,w6,w309,w0,w1,w3,w5,w4] 0x20f8486f745ce041e0731ac639891a52a49c5cb8205450340888102428043c44801c0c2c08402d40902,
mkSt [w2,w6,w0,w1,w3,w5,w58,w4] 0x44890a04490022000cc1f3000d9b38680182a051142a08805c6c44b8340c5088802c283c24045408201006402d50902,
mkSt [w2,w6,w0,w1,w3,w5,w58] 0x261ae4cd615b5e1c1ad94101010101000000000013060b464b0c0b85458080c2488103c204438c85002c0c80cc01c00958985,
mkSt [w99,w2,w6,w0,w1,w3,w5,w4] 0x24168901e0014e12000c610004049b1c242180058a00240c0820b45cb0b888046c545008241c44803c100c0640dd50902,
mkSt [w98,w10,w2,w6,w0,w1,w3,w4] 0x1cd742105bdb051062401cd62c0a20c494005044543cbc0c6000242008887868101c01540801,
mkSt [w155,w2,w6,w33,w0,w3,w5,w4] 0x28bbdaaba4a6f4c9298a2087b9aa62d4a4a0b450b838781c008c107404b0443c0c80606c2c5468082540b80,
mkSt [w2,w6,w51,w0,w310,w3,w5,w4] 0x2709b1c67c9ec8ba0079dc763caa9a98b53420b86454501c883c1024280408440c68806c2c0e940981,
mkSt [w155,w2,w6,w51,w0,w3,w5,w4] 0x28a9c24a8bd5043d0841dc769dc9a2a0041c20b4b838501c881004b0443c0c80686c2c5408240ed40a01,
mkSt [w2,w6,w0,w1,w3,w5,w311,w4] 0x2db288209a488a81a69e69a71c39c71a5966165946060cc1cb4683c446c0c5088802c2804c834b05408241006948b01,
mkSt [w2,w6,w312,w0,w1,w3,w5,w4] 0x288a8aa82a09a00247a242071e7088095a8586607685c20b83854501c088810242804683c60440c806c2c10148a81,
mkSt [w2,w6,w313,w0,w1,w3,w5,w4] 0x2d1ad2117cdef93a307b5cd6bdaa6294b520ccb468b8e454b0501c088c1024280460443c6c0c802d40b00,
mkSt [w2,w6,w0,w314,w1,w3,w5,w4] 0x2308be309460f6b9ad6ad8b5ad695252941c38205468b850340c88242c08443c1c80100140900,
mkSt [w2,w6,w0,w1,w3,w5,w315,w4] 0x230031ef6b9ac22163140eb188e9529294283860b43cb044bc8880b80c2c00c054682404540881,
mkSt [w316,w2,w6,w0,w1,w3,w5,w4] 0x2eafeea7aa773489edde602e8261c5cbc0c341c547cdc243c441020008008412d00782,
mkSt [w2,w0,w1,w3,w100,w7,w4] 0x208e401905091e1c9a5916c2c2d716c004948000000206414945450242c04383468443c001014404401c00d58804,
mkSt [w34,w2,w0,w1,w3,w5,w100,w4] 0x24b838ab7996e40d6d4318c63c6002d49400380c1c685448242018147cf43c440410c80000d40901,
mkSt [w2,w6,w0,w1,w3,w5,w156,w4] 0x154a82e2509c0e4460f01e388539680146df2352910230c60c8b438b0547cb848403c087488802c0c240020441015c15814950a83,
mkSt [w2,w6,w0,w1,w3,w5,w101,w4] 0x2918c27194a307bdcf7800b000094a92940038d468205450b848403488802c443c1c24100c0140a00,
mkSt [w52,w10,w2,w6,w0,w1,w3,w4] 0x62681ac9b5922462b83c62038886b16a4a0fc302428383454e810087420601c0080443c2c16140981,
mkSt [w2,w6,w0,w1,w3,w5,w317,w4] 0x29404213946307b9cf78000000055292940060b468b05450b84840c888802c0c0038443c241017407d40a02,
mkSt [w2,w157,w0,w1,w3,w5,w7,w4] 0x124804c1244589203c50a1c2850d051a64b951c143192e4470acb4b054b838d468500c102434443c04002c00c17d50902,
mkSt [w2,w6,w0,w1,w3,w5,w318,w4] 0x2f6ac6949ce5183df08000c0000a52d4a480f8cc20b468e05450b848403488802c601c3c4424100c0140b80,
mkSt [w24,w32,w9,w1,w3,w5,w4] 0x2821272422211c9e851c80c0c0c0dac00000001890860b468b0448c281004742c0c006438201c54243c19c18c00c19958a04,
mkSt [w10,w24,w2,w0,w1,w3,w7,w4] 0x22085811e2c191163c911203c48d18ac509101c882020c90688020786824ac0854b02c043834600010443c00c16150902,
mkSt [w24,w2,w0,w1,w3,w5,w14,w4] 0x30d6b2edb556ca5254a420d8594f7358b524381868145030b8402908083454b01004f80c240044203c2d40c00,
mkSt [w24,w2,w0,w1,w3,w5,w72,w4] 0x269a41168865145808185a069c71a692411616512386020b47c408c281c54b0100c043824c83c442c16148981,
mkSt [w2,w6,w319,w0,w1,w3,w5,w4] 0x24f9446f741ce035e0731af609895a52a4ac205cb854501c0888102428043c440c6c2c8008404940902,
mkSt [w2,w0,w1,w3,w102,w7,w4] 0xf4b0a6e2dbc07ae9bae00c97ae00295000098680c9444b850247064043c38345400101e805401d50803,
mkSt [w10,w2,w6,w0,w1,w3,w102,w4] 0x1829422250665040480e38e01f30c70e69828818400b008747038201c5468500024443c100c8020148881,
mkSt [w2,w6,w0,w1,w3,w5,w158,w4] 0x2e58b06e454a00e61b1705e4416cce1060cd8275aa1227407060c8b468b054507cb848400c7488802c08443c202410002040881ed50b83,
mkSt [w2,w6,w0,w1,w3,w5,w320,w4] 0x2d604635a4e7183df0858ec8cc045304341c60b468b11c5450b84840c80c88802c082400383c441001d40b01,
mkSt [w19,w159,w2,w0,w1,w3,w5,w4] 0x2829ca227b58f31a067b9ac02d484a10839c20b468b0242cf81c547c74340c080410c83c440021820540a02,
mkSt [w160,w2,w6,w1,w3,w5,w4] 0x111febc981f80000000000000338901fb80000b464b06c0d2879252038b8443c00082c70f06850201c5460e81023000c01d50d03,
mkSt [w160,w6,w0,w1,w3,w5,w4] 0x111fdfb151f80000000000000274101fb80000b468b06d200c3888443c70f0240008806460201c54e87423818c04550b83,
mkSt [w10,w31,w2,w0,w1,w3,w7,w4] 0x10134330d28486388cacb2899218e81c09010ca086854002410602c7434700c3c044403c20110682,
mkSt [w53,w6,w0,w9,w1,w3,w5,w4] 0x18b6484b4892944568835ed039a062d4941c5c841034040c205474247c083c44802c1c0002d40901,
mkSt [w0,w9,w1,w3,w15,w7,w4] 0x201d190ed6cd0f9595979f111111119c1a1916d5800f860c000745469300438342c7c443c0c26c27005026827401d58806,
mkSt [w6,w0,w8,w1,w5,w15,w4] 0xe59405e9d9bc6ac93b86ac97a052ac02b52a41cf8c074c83c006844240c20542c385002c28000d50803,
mkSt [w6,w0,w9,w1,w3,w5,w20,w4] 0x13468318345801b00791603c78e1c3460014044820e0040702488802cc85468100828007c3c0444200c02c27950882,
mkSt [w103,w6,w0,w9,w1,w3,w5,w4] 0x2c0ea942c00951244a451160080d9e3400e1a0060b0024407020b45cb080bc1034280cc85474242c08043c7c441c002780dd50b02,
mkSt [w39,w6,w0,w8,w1,w5,w4] 0x65ddba1569cc92ed2408aee0404208fb56ad4b13854c0bc1c0cd83c2408f8384474686c2c607850000dc00801550b03,
mkSt [w39,w10,w6,w0,w9,w1,w3,w4] 0x52142109aa715ad705bc4d84d6751d2741c7c2c68108c3938e0bc0c4424002004743c1c780827940a01,
mkSt [w73,w2,w6,w0,w1,w3,w5,w4] 0x1a3068e8000593180089222008901b0e784833868c0002508484340d3c68c020442c00807424383c7c541c0810c29150982,
mkSt [w54,w2,w6,w0,w9,w3,w5,w4] 0x341ddbc3425c162a82e832a3c28685228049d00000000000d0601c7c84540c24083c6844382c2029c01c29810c29518705,
mkSt [w11,w2,w6,w0,w8,w1,w5,w4] 0x247084a24905105a078082074869858001429240e3020b40c3460687850c8547c08243c1c442c0002d48901,
mkSt [w73,w11,w6,w0,w1,w3,w5,w4] 0x265a6a265927964a29168a281e59c49a5265944da306820340d3c1cd8088844802c2804747c3c00c85429148a01,
mkSt [w73,w6,w0,w9,w1,w3,w5,w4] 0x18b64d849b2513c1637b5cd015a062d283986140d88524340c1c443c74802c0024547c200802d40981,
mkSt [w11,w6,w0,w9,w62,w3,w5,w4] 0x2abac9859b273431728ba0e3bdcd62d4941c20b480681034280c64c85474d87c08043c2c44001c2a140a81,
mkSt [w54,w11,w6,w0,w9,w3,w5,w4] 0x30e685a41454d18443d00e3c38e1a3058a12200c38b2a3c001c10340438c854242c083c0c7c80684400202b02ad50902,
mkSt [w6,w0,w9,w1,w3,w5,w47,w4] 0x2cb2a11aa189a41208e282071c79a71601419001240601cb4b11c8881442c5468100828007c04c03cc8440c27948b01,
mkSt [w11,w37,w0,w9,w1,w3,w5,w4] 0x22983c897a9ce3a9276ac8b031605250039820b4600410280c1c54747c083cc82c440002d40881,
mkSt [w22,w11,w0,w9,w1,w3,w5,w4] 0x12d4c52d8a610539aa781cd62d4749c08398602830c85474247c1c040c083c442c200002d40881,
mkSt [w11,w0,w9,w1,w3,w5,w7,w4] 0x194888190409001c0090d1b346c29824400160050910003050601cb45cb0040c1000345474247c3c082c442780dd50902,
mkSt [w19,w11,w0,w9,w1,w3,w5,w4] 0x2606951040024f08125cf1c008001e3800c16225011124407020b45c101c5474242c34280c083c7c0400c84427815950982,
mkSt [w11,w6,w9,w1,w3,w5,w13,w4] 0x1954a02944ca802200a90a13c7ce9c107001a0060b14004070601cb45cb088800c282cbc54742408047c843c44002780dd50a82,
mkSt [w55,w11,w6,w9,w1,w3,w5,w4] 0x2c0ea942c0094f244a45110008001e2800d181e58a0024407020b45cb08034281c7424088454100c2c043c7c4544002780dd50b02]
set_option maxHeartbeats 0 in
noncomputable def ptopD7p1 : List StD := [
mkSt [w11,w6,w0,w27,w9,w3,w5,w4] 0x24461511600882143c30b143830c1a06001180058a1220305020605c8050340c1c5424743c7c08442cc8002b402d50902,
mkSt [w38,w11,w6,w0,w9,w3,w5,w4] 0x2a30b15265051318487911e4078e1a3058a121418201100880b460801c1034280c38c844d82c08743c04c07cbc54002b02ad50b02,
mkSt [w11,w6,w0,w8,w9,w1,w5,w4] 0x2511c5693c0ef32cce3b1a0031805a9073142060b48050340c1c743c24547c082cc8440002d40901,
mkSt [w11,w6,w0,w8,w1,w5,w4] 0x32f6ad10f8bdb29ca520460b7b950b14c886c0cc8d87c08502024c0685460743c441c2c0000940b81,
mkSt [w2,w6,w0,w321,w1,w3,w5,w4] 0x2729c2728bd5073d4e731ac631895a9294a02054c068bc7c340c88447408603c2c1c78800140980,
mkSt [w74,w2,w6,w0,w8,w1,w5,w4] 0x18b6298a4c5294410843d8b7250d62d4940084353c7438203c442c0c60246854501c002a540881,
mkSt [w26,w6,w0,w8,w1,w5,w4] 0xf5bbf98f69cc92dd0408ade04004fdbb162c454f8bc6c0c1cd8682400383cd47444202ce4500802c2a401550a03,
mkSt [w2,w0,w9,w1,w3,w23,w4] 0x201f1916d6df025c41001a8c9916d492524704d04e8f8541c7c443c107404700c2c007868602e426c2e005158804,
mkSt [w2,w37,w0,w27,w3,w5,w4] 0x1f9d49a01f9d5ac9994ed681855696d049875054c486420542c440c7008747c683c1c7800600142f42d80802f000958806,
mkSt [w38,w2,w37,w0,w3,w5,w4] 0x23588b601f58970b571712cb5cd2d7145b58945504c20c01c78b054003c74387c10bc440c68040142fc0082f82d958885,
mkSt [w2,w37,w0,w8,w1,w5,w4] 0x1bfe97e1bd6e32ef575a0e74f5b825d286a6683cf8202c0c7008747c445468001c600142dc02c30008009000918787,
mkSt [w2,w37,w0,w48,w1,w3,w5,w4] 0x20e8360e7b1cd5b12b5a88a529484250841c20385468bc7c0c4474083c101c78040140800,
mkSt [w75,w2,w37,w0,w1,w3,w5,w4] 0x18b6298b4c1694110843c8e2b40062d4941c8460787020443c2c0c0474681c547c0000940801,
mkSt [w22,w2,w0,w27,w3,w5,w4] 0x1cdb07221cdb201edb101246d312545846cf0e584ec64c0bc20540c08742468003c2c441c306030801430400d58884,
mkSt [w38,w22,w2,w0,w3,w5,w4] 0x1f188b24231896cb20d6d2cb12d2d3145b189454c4cc0bc7820b8b054746800387c2c1c44283c0c01400c30c30558904,
mkSt [w22,w2,w0,w8,w1,w5,w4] 0xe9b9390e93c484dd01d24dd4a96248bb16258f8c0bcd820680c08743c542444001c2c603002c01400d50903,
mkSt [w22,w2,w0,w48,w1,w3,w5,w4] 0x12f4b92f835ee6356c6292b529484a10841c385468bc7c44741c0c083c2c7828200140800,
mkSt [w75,w22,w2,w0,w1,w3,w5,w4] 0x32f2b2e7e678b50df1ddc032ea61c84607420443c2c280c245468301c0000900781,
mkSt [w2,w0,w1,w3,w5,w161,w4] 0x126002a126c3163568a89311c315ad56b55ab4b4b054c00cb8380844243c742cf8006020bc6878043007c15950b02,
mkSt [w104,w2,w0,w1,w3,w5,w4] 0xedb516624db5822cd580e10df5204171d1b57170906494b8247820542c0c08681c60443c7400300409407c3102e005158985,
mkSt [w22,w2,w0,w42,w1,w3,w5,w4] 0x1735dd76ad2727c5f07b96c6b5895a52a4a03c546494d468bc315c28d8741c140c083858442c24200140b80,
mkSt [w43,w22,w2,w0,w1,w3,w5,w4] 0x1ac6c1ac53d4a4b529501a00000e6b16a4805cb86420443c2c28683854241c300c0140800,
mkSt [w22,w2,w0,w1,w3,w5,w4,w44] 0x2b49bdf28c60f7394e7318d5b1694a9294a0382060986894442cc828741c0c08cc3c543024bc0140a80,
mkSt [w10,w22,w2,w0,w1,w3,w5,w4] 0x26c92e2c5414a4bd29500e00000e6b16a480a8b4b0b88c381c546830246020443c2c28000d40980,
mkSt [w2,w6,w0,w8,w1,w5,w7,w4] 0x202800f1e3880c1a300cb110e14a12211820a043081e182868f868b0b4542c38006cd82450743c446018c00d50802,
mkSt [w2,w6,w0,w35,w1,w3,w5,w4] 0xc68f163868a013058a52090a06699121401d9856404027088b4b054443cc04d60101d307460786831801c04401518784,
mkSt [w2,w9,w1,w3,w7,w13,w4] 0x1478516c39368d2a3359bf6435f634649e5210f83c549c2c74044c606800780c3427032428c04432027405518707,
mkSt [w2,w0,w8,w1,w5,w7,w4] 0x1416819b5b635e12209f4a12169b500ed8d6cd58cecb0b454d83c7434f80c4424686000782c500900dc0500142802e158886,
mkSt [w2,w0,w1,w3,w7,w162,w4] 0x12a812a25298662490225f2115191f169c968a96830f8649454107c240844742c340c3800783c68049c2e000005032d58a04,
mkSt [w2,w0,w35,w1,w3,w5,w7,w4] 0x20861e18049c14029a1812000116141288c0048280c60c8cc40200880f81cb4b054443cc03404742c1060786800001c04401558804,
mkSt [w2,w0,w35,w1,w3,w5,w4] 0x868265da593a208621da11f0f218d165b164b964d0f898b00c7c4c3d3008742c54384410681c7800600dc00012401c04401558a06,
mkSt [w2,w0,w48,w1,w3,w5,w7,w4] 0x1b28acf0529eb7358b521293a106300e630c601cb4b03800345468b87c44740c3c10780433540901,
mkSt [w10,w2,w0,w9,w1,w3,w7,w4] 0xa8c95200a8c9a0001000e941f0e9c1a140c041816000a8c90020e8203c44106004700098942c780c7c74683433c33827801558804,
mkSt [w2,w0,w322,w1,w3,w5,w4] 0xf6912a8f69447aea24c92e921680f5d286cc06454c0bc0c3820440874c4282c783c68001c2430602e431150a82,
mkSt [w19,w2,w0,w8,w1,w5,w4] 0x229b232a229328269b100ee2d314d4d85c1b185854cf8c0bc381cd878343c0c08246844740020542c605015800c28009158a84,
mkSt [w19,w2,w0,w48,w1,w3,w5,w4] 0x28f9ba4f8c1ee6356c6294b529484a10841c20b4b038bc5468b87c4474340c081c3c1078040140a00,
mkSt [w105,w6,w0,w9,w1,w3,w5,w4] 0x230a889230a84b204234b141a00c02082100c3458a12203850208804dc3860c8443c247c2c086800781c2b001d50882,
mkSt [w2,w6,w0,w8,w1,w5,w4,w106] 0x596aa25a88168266248a078b70612640a5a2a2638b07850bc68540c6c30381cd87424082cc0003c442000d48a81,
mkSt [w2,w6,w0,w323,w1,w3,w5,w4] 0x2a9289aa90d89681c79671c3085a06985145945064020b46454bc3c4c7c0cdc44742c08b038006c88107834d48a81,
mkSt [w2,w324,w6,w0,w1,w3,w5,w4] 0x30b30a30b3ee8a180000034030b2890080c20469a08c0bd6c20543c106024742c0c1c786804400d10782,
mkSt [w34,w2,w6,w0,w8,w1,w5,w4] 0x1ac6adab54d509458b83dac4210e6b16a4a0850c6c5038601c68547c00740cc03c44242c2140980,
mkSt [w81,w6,w0,w9,w1,w3,w5,w4] 0x1a055b4502cadc1a0b55222019490084828a9680089c82989492010c0c0840c381c44683c24742c08787c00602035c35829401c35558885,
mkSt [w2,w6,w71,w0,w8,w1,w5,w4] 0x1219291292280f72281e70061a01861651229c38a3055511c6878340c14381c745008244460200036548901,
mkSt [w2,w6,w8,w1,w5,w13,w4] 0x1e8e6a191929241ea66522e2c0c522ce948a891484c1cb138540c382c84d83c442408f86074bc685000780dc18c01028158a84,
mkSt [w10,w2,w6,w9,w1,w3,w13,w4] 0x2c1248ac10a2ca29451452aa269228147ac11829448209ce474443c24381d391d740c8460707c4c68bc780027948b01,
mkSt [w55,w2,w6,w8,w1,w5,w4] 0x209921262095242299121ae0d916d6da0019120c16cf8606c20d878c068743c542444001c0c2c38500dc01428008158984,
mkSt [w325,w2,w6,w0,w1,w3,w5,w4] 0x18b6298b8c08343d080358e51d0d62d4940050bc34783820443c100c742c6054681c000ad40881,
mkSt [w2,w6,w21,w0,w8,w1,w5,w4] 0x1715c170a4a309ca307b5cd6b5ac5a9294a02cc0bc685450340c381cd8740978603c4424200140a00,
mkSt [w82,w6,w0,w9,w1,w3,w5,w4] 0x2c8db4502c8dcda095522e01947008482889680069c82989492068d0c0840c381c44683c24742c0800787c602038810c2b001c38558885,
mkSt [w2,w83,w0,w9,w1,w3,w5,w4] 0x4d6db4b04d6dcda174923211714c08a84835480069c84988892068c0c0840c381c44786824755408603c7c200039012c2b001c38d58885,
mkSt [w2,w6,w0,w326,w1,w3,w5,w4] 0x2ce2c92ce02b28d00000000c8faa60d4c2ca240000c54e83820443c7c100800601c786804418c0ad10703,
mkSt [w2,w6,w0,w9,w1,w3,w84,w4] 0x2c6db4502c6dcda075524a28696a00482869680091cda194f120e8e8c4bc4c0c381c44683c247c7554080078602039812c2b004439558905,
mkSt [w76,w2,w6,w0,w8,w1,w5,w4] 0x2b93fd3bd2980812cc8a1aca2091848c02371850c40b0b4546c0c60681ce8782c24003c4412418c01110783,
mkSt [w2,w6,w0,w27,w8,w5,w4] 0x24e824e624c12220d10e1c1edc1c1c1488db149a9a8f86420c0bc6c0c240838744454683c2c1c5060003a001400836558a04,
mkSt [w2,w6,w0,w27,w48,w3,w5,w4] 0x40c600a4444820624412162140e1e3870e1c3664380263818bc5484340c601c4424682c7408703c7820000082b150902,
mkSt [w38,w2,w6,w0,w8,w5,w4] 0x212a211a271e2423141e0ecb16d6d6d85d00185850c54c0bc386c217cb07c3c7478f86860d81c440c2c000140083a036558a84,
mkSt [w38,w2,w6,w0,w48,w3,w5,w4] 0x2c8ad2688c9117c10f7b1cd62d474a0e739c20b438bcb87c340c8878742c08b0543c1c801000446940b00,
mkSt [w2,w6,w0,w17,w8,w9,w5,w4] 0x1834614180048c014c911202990e1e0870e1c3460b14a44070f8447c8450340c381c24546870083c742c6000203a83a150a02,
mkSt [w2,w6,w0,w8,w48,w1,w5,w4] 0x182c600a62c90c2448813204048e1e3870e1c3664b90124018bc54847c340c601c6824447408703c782c20000082a550982,
mkSt [w75,w2,w6,w0,w8,w1,w5,w4] 0x2eae6e63e21f9ddf4970c42ea61d884346074203c442c0c246854501c002a400900782,
mkSt [w2,w6,w0,w8,w163,w1,w5,w4] 0x341419c283ce1a1e02262ee00b282920910ad1214e8000b4acf8202c506c00446874240c18601c15818c00c3ad18704,
mkSt [w164,w2,w6,w0,w8,w1,w5,w4] 0x1ac6b9a75494a7459053dac4210e6b16a4a0846d8060f82068542c0c744400383c24501d40900,
mkSt [w2,w6,w0,w17,w8,w1,w5,w4] 0x1c18481c7c671a02060859649409249218440a28808f854203cbc2c340cd874082450601c003b402d48802,
mkSt [w2,w6,w0,w17,w8,w5,w4] 0xc26305920144808563878e1c3848c1aac68d0f8b0c0bc6c0c24203c0838542c507468601c003643a150982]
set_option maxHeartbeats 0 in
noncomputable def ptopD7p2 : List StD := [
mkSt [w165,w2,w6,w0,w8,w5,w4] 0x252e252c2b222629222610871898989a5f00da5a588d4c0bc6c0c204408b07c3c74f8381824502c68601c78000dc3a002c36558b84,
mkSt [w327,w2,w6,w0,w8,w1,w5,w4] 0x20d65e165568a94d32946087bded6016a4a0f9888450340c6020740864e0458414d8543c382c1c00243a140b81,
mkSt [w2,w6,w0,w8,w1,w5,w85,w4] 0x1412411a4a201d6a261229859620059610e49038a001cf84534b43c2c0c3938d8740850202460000dd48901,
mkSt [w166,w2,w6,w0,w8,w1,w5,w4] 0x22f63a675414a4c9294c60f4210e6b16a4a18c34601c68f8203c442c0c74b4c838b050002540980,
mkSt [w2,w6,w0,w167,w8,w1,w5,w4] 0x1745dd67b569384a11835ed6b9ac5a9294a190f9386854bc107c34180c381cd874083c44602c24200140b80,
mkSt [w2,w6,w0,w8,w1,w5,w4,w328] 0x2a059629681626241622011e201e0a42da1c1a1a1a00181614064a100383c4590d4bc2c340cf81cd874085854514c2420002803640800900083b958a86,
mkSt [w329,w2,w6,w0,w8,w1,w5,w4] 0x18b64d924c5294410843d8b7250d62d4941548d484343874f8203c442c0c54602468501c002a400940982,
mkSt [w168,w2,w6,w0,w8,w1,w5,w4] 0x18e649875454a4c1294bd8e4210d6156a4a1488434f868381c54500024454c3c2c200c7436540901,
mkSt [w2,w6,w0,w8,w42,w1,w5,w4] 0x1785ded582e148ce51835ed735ac5a9494a05864e068d4bc51845434140c381cd874083c602c4424200140c00,
mkSt [w43,w2,w6,w0,w8,w1,w5,w4] 0x29b24288778ce6700c66898b1800a4a0e628843460d874203c442c0c2454501c0002d08781,
mkSt [w2,w6,w0,w8,w1,w5,w4,w44] 0xa8b820a1e7a67a489681e69a71a69a38a5a04a40020b0b450c46854340ce41cd87408242c60c83c440001548a81,
mkSt [w10,w2,w6,w0,w8,w1,w5,w4] 0x372f4390761ce6618c66b12b3980a4a0e628b0b46020741c68545000243c442c0c01508781,
mkSt [w330,w2,w0,w1,w3,w5,w4] 0xf5d12a0f5d4c92e92407b1a02c6cf9b366cc864c0bc782820540c08746068443c2c386c30002409431150a02,
mkSt [w2,w6,w0,w1,w169,w5,w4] 0x106a41746ab509a91d449311d447cf9b3e6cd854c0bc6c0c20883c2408f8384468601c782c50740002c28150a82,
mkSt [w2,w6,w0,w1,w3,w5,w28,w4] 0x27293df14a60f739aa731866318b5ad4941c38bcb4b0547cb80c88443c2c0820746878100140980,
mkSt [w2,w6,w0,w1,w3,w5,w28] 0x26e826d9654f63211b195e80de835f145ccc4b55028f8bcb07cb80c88443c2c8008385478681074200002c08033400c00958a05,
mkSt [w331,w2,w6,w0,w1,w3,w5,w4] 0x28b9aa4b4c5694410841dee39ced62d4941c20b4b0b834887838bc54687c00741c3c10440c8140a00,
mkSt [w170,w10,w2,w6,w0,w1,w3,w4] 0x1d1731d18421053e28181cd62c0a11127400680c7854e02c6c601074207c88b000b41c01540881,
mkSt [w2,w6,w0,w1,w3,w5,w171,w4] 0x2baa682091042281e71c49e6186986185165124143060cc1cb4b0547cb8bc0c8088443c2c08746810780033548a81,
mkSt [w2,w332,w0,w1,w3,w5,w4] 0x192be3b962bcca10e60000000007d19bbe6c68c4b464b054b8300c8844802c240800bc38203c741c78c0681009400c07d50c83,
mkSt [w2,w6,w0,w172,w1,w5,w4] 0x126112b926f28b309450ab0a8508a48d3972e454bc6c0c8820803c2c2408f8c05038447468601c78100002c01550b82,
mkSt [w173,w6,w0,w9,w1,w3,w5,w4] 0x1c5870c030e78e2a22a131a129102240848203c70d182c509055947c8410340c381c4468247008d8743c602c7800202943e550b02,
mkSt [w107,w6,w0,w9,w1,w3,w5,w4] 0x2adadaa37ba94339a59c2508460f7350b2a85c20801034280c381c5474240804683c7c2c604400c829540b01,
mkSt [w2,w6,w0,w333,w1,w3,w5,w4] 0x2a8a898a8a792281c79471c61a6006184965124883820b438bc5468b87c340c8844742c083c1c801078003d548a81,
mkSt [w108,w6,w0,w9,w1,w3,w5,w4] 0x2a08a13140890c244840c162088e20387129c3460b14244070c0b468801034280ce4c854b0242c087c603c1c44003f82b150a82,
mkSt [w2,w6,w0,w334,w1,w3,w5,w4] 0x2b1a4271932307b16f7b5cd6b5aa62d4a4a0ccb4e0c454687c340c1c44742c08603c80c810780140a80,
mkSt [w2,w0,w1,w3,w174,w7,w4] 0x1c6234b568e78e3b2d541990e549324a1a9250c0640094b854507438340c683c4404101242e042401d18804,
mkSt [w175,w2,w6,w0,w1,w3,w5,w4] 0x28c9ae4c5454a499294a20f4210e6b16a4a144b4b0b88878c01c546850007424203c44100c8140a00,
mkSt [w2,w6,w0,w1,w3,w5,w335,w4] 0x26b5ca4b4a5728c6118b9cf739cd6ad4941c605450b8340c802420443c2c087478681c100140980,
mkSt [w176,w10,w2,w6,w0,w1,w3,w4] 0x2eaf6e822233eb23aeb431aea61d878381088443c2c0024201c7454680c43500781,
mkSt [w2,w6,w0,w336,w1,w5,w4] 0x10305caf6ebcaa529b80000000e72f5cb75cb864b0b454b86c500c388880442c2408003c60201c7810746823018c01d50c03,
mkSt [w337,w12,w2,w6,w0,w1,w3,w4] 0x1ee7cdee6318c849d1641ee6b16842149420c478f038443c7c0c24bc6c207410605468001d40980,
mkSt [w2,w0,w86,w1,w3,w5,w7,w4] 0x1b28b1105adec734cc5a52a425273810739cac1cb4b060005468b8504474340c3c10780445540901,
mkSt [w19,w2,w0,w86,w1,w3,w5,w4] 0x20f83a0f8c1ee6356c6294b529484a10841c601c5468b8504474340c083c201078040140880,
mkSt [w2,w6,w0,w1,w3,w5,w338,w4] 0x2d6aca5452a728c5918bdf07bdee7316a4a06020b4b05450340c8024c8443c2c0838741c7868100140b00,
mkSt [w12,w53,w6,w0,w1,w3,w5,w4] 0x1ee7c86e6c5cd4c122101ee319885a00a5a05cbc3420552408882c0c803c7444101c002412d40901,
mkSt [w12,w0,w1,w3,w15,w7,w4] 0x1a7b6e98f2f604379a4e4d59b1e929a3345214c0006494b838245444040c10683c05405046c43443001d18706,
mkSt [w12,w6,w0,w1,w3,w5,w20,w4] 0x244488a14404869e2828e0a284871a103870e2c5ac1424407038c8b4b124088880443c2c0c74b82068540041843550902,
mkSt [w39,w10,w12,w6,w0,w1,w3,w4] 0x2b2ad1526318c9aa51642ae6b1685210942054c4603c2c3938e0bc0da044002088e41c6878740940a80,
mkSt [w12,w6,w0,w1,w3,w5,w47,w4] 0x210029524c62a83dea48dcd100835ad4941cb4b0c0b808c86088443c2c0c800010e4546801d40901,
mkSt [w19,w12,w11,w0,w1,w3,w5,w4] 0x263490c223428f1a3080f1a1a70a143460b149c4870e1c407020b4b0381d24443c2c0434080c7410c868540048443550982,
mkSt [w10,w12,w2,w0,w1,w3,w7,w4] 0x1823012cf0c68a1badb2ba899a28681c098204316005460007868f0ac2c040c347410443c03c43510782,
mkSt [w12,w2,w6,w0,w1,w3,w84,w4] 0x1ac82dac9c98b4c5294b9b05bd2e6b16a4a0c4103479243820443c7c0c24744c601c68540140980,
mkSt [w339,w2,w6,w0,w1,w3,w5,w4] 0x1ac6adac5454a4c1294a1af4210e6b16a4a0b834783820443c100c806068541c50007540880,
mkSt [w2,w6,w0,w340,w1,w3,w5,w4] 0x1b36c9b3a367284610839ee739cb6b16b4a0605468b850340c1c4480242c08383c747820100140a00,
mkSt [w2,w0,w1,w3,w109,w7,w4] 0xea08e663cbbc74d59ae4c009ae52394ab520060680c34447c242c643c38945400049c4ac04401550803,
mkSt [w10,w2,w6,w0,w1,w3,w109,w4] 0x20b7a94b4b56942108441cf5350062d4941c6078884c2054687c00241c803c442c0c01540801,
mkSt [w177,w2,w6,w0,w1,w3,w5,w4] 0x240a8921e003ce120064d180061217142470200509001e300860b45cb0b8200c881c547c100824803c44004c40dd50902,
mkSt [w2,w6,w0,w1,w3,w5,w341,w4] 0x48903a24898004003c79f4400b8c305801626042122638105c20547cb84840340c88802c10083c24441c004c402d50982,
mkSt [w178,w16,w2,w6,w0,w3,w5,w4] 0x249941e99d133849d1641ee6b16852508420340c20f0c0bc78100074b044682c2438081c543d40a00,
mkSt [w2,w53,w6,w0,w342,w3,w5,w4] 0x1cd72e653c9ab8460983dcd011286216a620b0b8340c641c54883c1008247c20442c68008029140981,
mkSt [w178,w2,w53,w6,w0,w3,w5,w4] 0x20a83e6a449088c14f71da7634e9829e801cb834381c7c088810b0443c0c8068202c5400244e540981,
mkSt [w2,w6,w0,w1,w3,w5,w343,w4] 0x318bca56ad2928c20f8b10d6318a52d4a4a06020b468b0e0547cb84840340c88802c081cc03c4424100140c00,
mkSt [w2,w53,w0,w1,w3,w5,w7,w4] 0x2544802a43c8801a003521828000102c5000d440848a1238080cc41cb45cb0b834547c08102c24043c44004c40dd50902,
mkSt [w19,w2,w53,w0,w1,w3,w5,w4] 0x1c0a710060054f9a0000e1a00544862424b011e4020f1c30605cb820547c102c24340c083c041c44004c415950802,
mkSt [w16,w54,w2,w6,w0,w3,w5,w4] 0x24f939ac9d273749915220f4210e6b16a4a0340c20f0b054c0bc78100074682c24381c44083d40a00,
mkSt [w16,w2,w1,w3,w7,w13,w4] 0x1a7366a9d17688399651b2d9619a325b2c421434640c24c0102c5400789c04683c0442e04fc4c04bc05518706,
mkSt [w10,w16,w2,w0,w1,w3,w7,w4] 0x62601702b58b2358b7b9ac5a9281880521c54f0c400786810743834602c040c443c4c140801,
mkSt [w10,w16,w2,w6,w1,w3,w13,w4] 0x2d58c2d55294aa523054e51829ee6d56a4a42054886010786874381d391c0c844c24c43c7cbc440140b00,
mkSt [w344,w2,w6,w0,w1,w3,w5,w4] 0x1a61a91a61489851e81e79e41a41051271a616552445cb8340cc020443c1000803868247c541c0851148901,
mkSt [w2,w345,w6,w0,w1,w3,w5,w4] 0x20ea4dae63dcc8ca318c1ee6b1285a10a5a0b468340c601c54b07c88100824c0bc3c442c008140a00,
mkSt [w2,w6,w0,w346,w1,w5,w4] 0x1ccb1ce69cc11484c114a4a2c11e144a84c11252d24f8386db80c20d8e8682c240844506078741c0036412452801158984,
mkSt [w39,w2,w6,w0,w1,w3,w20,w4] 0x118aa51841707a1ef7b8c32080c62d4941ce0547c0cc08820443c2c08801cc86878100000940901,
mkSt [w2,w6,w0,w1,w3,w20,w7,w4] 0x2e58b93184c58b284c810244080f801e64ba13c70d582c5058c8381dbc547c3450c13024443c1088046da4802068782c0c856950b82]
set_option maxHeartbeats 0 in
noncomputable def ptopD7p3 : List StD := [
mkSt [w29,w0,w1,w3,w15,w7,w4] 0x29262109536562211e1d48131a15441700018757170f8c078641468542c480451304094347438443c1014057401c57057805558a06,
mkSt [w77,w0,w1,w3,w15,w7,w4] 0xd5d165ebd9c06af97b86ac979800a4b0000006494c00834540004380c6874443c501057c05001d50803,
mkSt [w179,w2,w0,w1,w3,w7,w4] 0x24191922121920a099209e0e1d0a109494951680148f864506078984494340c100054683c3874045885842e005158904,
mkSt [w2,w63,w0,w1,w3,w15,w7,w4] 0x20305ee1d2878f9e382001a0808c0000509010040700001c00dc685410c035c1ad30240c04382c443c58401c05550803,
mkSt [w2,w21,w0,w1,w3,w15,w7,w4] 0x35845b84a50568e99ca0358b525043882600440c34543c5060241004002c786801c05508702,
mkSt [w2,w0,w1,w3,w347,w15,w7,w4] 0x3cdbad02c2c80e81c70a72ca246a4a284ba01538a68f800c0345450b8443c10046078682c05058d10782,
mkSt [w2,w0,w1,w3,w20,w15,w7,w4] 0x325130038031900468a469804d453028b102d50312020860a008540c7cc080443c681004002c7855c59026c05118704,
mkSt [w2,w0,w1,w3,w20,w7,w4] 0x364007a14a4e06a953c5c4e197838126a724ac012232b9009454507cc1a4003c442c340868040c78105a456059055c5685945a05980540516088a,
mkSt [w110,w2,w0,w1,w3,w7,w4] 0x20c79f9d5d5b98d8838356d647854294ce4f854280c38443c541004c09834942400f87868505a826c00056005405158806,
mkSt [w2,w0,w1,w3,w15,w14,w7,w4] 0x2902095376e68c9aeda68926bc6305583176dd2900203a5428345450f80c2444783c6810042c5a05ac55c04001c05118686,
mkSt [w111,w6,w0,w1,w3,w5,w15,w4] 0x20b029eb4a56a7216e718e41880d62d4941cc07850382420443c2c0c6000c854681001d40801,
mkSt [w2,w348,w6,w0,w1,w3,w5,w4] 0x1d3735d38494d5c54b5c1ca6b168429084a054b8343860203c2c0c448c88c068101c00787540980,
mkSt [w2,w6,w0,w180,w1,w3,w5,w4] 0x251942519ca3073dce734ad6b5aa62d4a41cc0bc5468b8500c884480242c083c207874100140980,
mkSt [w78,w6,w0,w1,w3,w5,w15,w4] 0x20b029eb4a56a7216e718e41880d62d4941cc07850382420443c2c0c6000c854681001d40801,
mkSt [w181,w2,w6,w0,w1,w3,w5,w4] 0x3736f73b72e5266623e227b72ea60783820443c2c0c88c01068bc54007500780,
mkSt [w2,w6,w21,w0,w1,w3,w5,w20] 0x2749d674409ac04e4c8a4508420f718ab2006454c94c500c2488443c11c408382c7868c080200001140a81,
mkSt [w2,w6,w0,w3,w5,w20,w182,w4] 0x1a580542a50985264888d224050f102030f1e3828c5628488064b0c854b47cb80cc03cd888442c09a420688078100059459d50b02,
mkSt [w2,w6,w349,w0,w1,w3,w5,w4] 0x261295104000d09c0000d1e0070b9a3c5c1010e54800241ca020b45cb854501c080c88102428043c44806c2c06404950982,
mkSt [w10,w2,w6,w183,w0,w1,w3,w4] 0x2f4bca52b56909ce728a52983dee6b16a5245460443c0c500010883938e0bc6c8168207868081c2c2540b80,
mkSt [w184,w2,w0,w1,w3,w5,w4] 0xf5b26a135b3c72d943c930941064e993264b86494c82478c4bc540c08681c38443c2c3074000409431150a02,
mkSt [w2,w6,w0,w350,w1,w3,w5,w4] 0x291a42919ca3073d4e731ac631895a92941c2038bc5468b87c340c8844742c083c1c7880100140a00,
mkSt [w10,w2,w6,w0,w185,w1,w3,w4] 0x334ce2f6ac6b394a4794230841cd62d295245460b4b07c68100c448870083938e06cc8c4203c2c7874001d40c80,
mkSt [w351,w2,w6,w0,w1,w3,w5,w4] 0x2c4acf08016e285b6c340043ac70092002ca000a0385cbc0c3420547c08243c1044801c004c412d10782,
mkSt [w352,w2,w6,w0,w1,w3,w5,w4] 0x247a252079271248000000030c30c6802d85944803460b4b054b82c6c443c50000824387868881007c62548902,
mkSt [w2,w6,w0,w64,w62,w3,w5,w4] 0x20d832047c1ac7c1ac0296a3a9491106641cbcc0845468340da47c088060443c200025c00540802,
mkSt [w54,w2,w6,w0,w64,w3,w5,w4] 0x2489ca289451073d0e72dac5ad474a0e739cb4c0bc10340c88787408b0443c601c8000546940980,
mkSt [w2,w6,w21,w64,w1,w3,w5,w4] 0x290a3e909c54f9460f731ac631895a9294a02038c0bc546850340c8844740978103c1c78800140a00,
mkSt [w60,w54,w2,w6,w0,w3,w5,w4] 0x20d8316a8ca312c06f11dcd39c0c5a80941c340c207cb054c0bc7800746824381c44083c00540901,
mkSt [w2,w6,w0,w1,w3,w5,w353,w4] 0x252036307bdcd4a4627c90313d8a5ad4a4ac60793869b0440c8880b808387c003cbc542404540901,
mkSt [w19,w60,w2,w0,w1,w3,w5,w4] 0x2a1a812692079c68c31c6a281e71a6174944924904020b4b05524c01c78681074340c007c0438bc443c084c148a81,
mkSt [w60,w2,w6,w1,w3,w5,w13,w4] 0x1d4045534a651a418a4bdef7bde46b14941c60b4b0540c883810bc4c786800b87408c0443c2404540a01,
mkSt [w30,w60,w2,w6,w1,w3,w5,w4] 0x1b66ddb6a568b5354a5ce51badee69d8b5246854340dccbc48401038207cdc2450c19c2c443c801c0140b80,
mkSt [w2,w6,w0,w62,w3,w5,w47,w4] 0x29404e524c62383df0810ee1880c5b94941cc054b4b050b8c80da488443c2c0880006078681001d40a01,
mkSt [w19,w11,w2,w0,w62,w3,w5,w4] 0x28d9c1c5639b093a3263dcd031695250942020b404783c64c8547cd8340c0861a468101c440059540a01,
mkSt [w11,w2,w6,w0,w79,w5,w4] 0x22242220201e1d455d5d58dad8d8cd41c4c182cd401d020b8500c888025a4b01c5408c03c60c87c02c64c65012c6286542a958907,
mkSt [w2,w0,w1,w3,w47,w7,w4] 0x1d139b13474d601d1e09521d160944131b0b094b19150b00c082c7c68cc9434540444003c1056866c01c59003c59558806,
mkSt [w354,w2,w6,w0,w1,w3,w5] 0x1bf447c91ee0000000000000037611e03c0000b4b0b86c500dd879d4f84464c0000839a53c202c1c3cc85598106023000c01d50d83,
mkSt [w11,w2,w0,w1,w3,w7,w13,w4] 0x1464c030440d04320c38130082012c20a1a1800512201400e0680c80780854240434009c3c4455c68c04405518684,
mkSt [w186,w2,w6,w0,w1,w3,w5,w4] 0x1cf8ae0f5298a7218b500000280e6b16a480b4b05460bc7868b800c808383c447c882540880,
mkSt [w11,w2,w6,w0,w1,w3,w5,w56] 0x1ac6cdac8b59390e529460f338006b1654a03c0c6088782c20446578082480683810c8540001140981,
mkSt [w11,w187,w6,w0,w1,w3,w5,w4] 0x2ac8c86c5358a9d2609c9b183dc06b16a4a020340c61ddac10281c54747c082480043c2cc8440002d40a81,
mkSt [w11,w6,w0,w112,w1,w3,w5,w4] 0x28b9c86b9323043168235ed039a062d4941c20b460799834280c1c5474247c08043c10c8440002d40a01,
mkSt [w11,w188,w6,w0,w1,w3,w5,w4] 0x2cdb42cd5b9aba5694a4e5182d4f7358b52420340c6088783c381c44d87c0875a4248068c854100140b00,
mkSt [w11,w2,w6,w18,w0,w1,w5,w4] 0x21b0864c61416f058b6ee1bb4680c63058a0200480c820386020b4340c682c78c85408243c101c44005286ac01150803,
mkSt [w2,w6,w189,w0,w1,w5,w4] 0x1cd91d16c69724dc9116e2e099165e08c6911494544f8386c0c20d83c2c240868504474601c78005286e812401158904,
mkSt [w2,w6,w21,w190,w1,w3,w5,w4] 0x296a4e96ad173946d37b5cd6b5aa62d4a52054382068c0bcd07c340c884480500978103c1c78740140b00,
mkSt [w191,w2,w6,w0,w1,w3,w5,w4] 0x262c90a222c68916286d0172a4c61e383060d3404b14240060e4b4b03488783860443cb8080080f81068547472c72950982,
mkSt [w26,w29,w6,w0,w1,w3,w5,w4] 0x2ebb2ab41b04a1cc4a4c80b5462e62c0941ce4b4b0546cf880080461301cd43c50902410007438446811540b81,
mkSt [w191,w2,w0,w1,w3,w5,w7,w4] 0x184480a143c4891c2860810284870e1c6870e3004614244070ac1cb4b0783860443cb80434f81068547405000150882,
mkSt [w26,w29,w0,w1,w3,w5,w7,w4] 0x1f5a29534a6512220203c0e525cd5994941cac1cb4b054b8f804609000d468502434743810443c03d40a81,
mkSt [w26,w111,w6,w0,w1,w3,w5,w4] 0x1ac6adb35494a4c5294c1ac5bd2e6b16a4a054b8353c2c601cd4685000243880443c20100d40980,
mkSt [w78,w26,w6,w0,w1,w3,w5,w4] 0x1ac6adac7cdef4c9294c5b05bd2e6b16a4a0b83460d4513c20443c2c0c24388054681c100140980,
mkSt [w113,w2,w0,w1,w3,w7,w4] 0x2a650728266514a2951492605312448e80cd188cc48206814541c08389844943c5024646034b8b40004b075c75812401d58a84,
mkSt [w2,w0,w114,w1,w3,w5,w7,w4] 0x1d392d7152a0b7b98b520a942106300e6318601cb4b038006c345468b85024740c443c100476140981,
mkSt [w10,w2,w0,w25,w1,w3,w7,w4] 0x26c65e6cb4eb44cd89921e8445ee9b16a4a068c4b43c2010880474381c45bc34a480606cb05000542540b80,
mkSt [w2,w0,w25,w1,w3,w5,w14,w4] 0x32c301ae904b22712a6692282081c69850e58e51638386c1814f8dc34b4b0b8a454681088800c0474500020443c2476548c81,
mkSt [w2,w0,w25,w1,w3,w5,w72,w4] 0x2aaa819c9046a27124de92282081c69850e58e51638602000b4b0b8bc54681088800c047450381c443c2476548a81,
mkSt [w113,w34,w2,w0,w1,w3,w5,w4] 0x22208186aacb2aa0001042692281e7263985944d03cb8546874602018156c086c443c10240c501cb4b0000476548b01,
mkSt [w65,w6,w0,w1,w3,w5,w4] 0x2d5ccf68255ce20f5cd00101010101189b46d89681060b464b0e0c0bcb8548880240800501c38683c44741078007c23000477d58b05,
mkSt [w115,w6,w0,w1,w3,w5,w4] 0x122be3b962bd0390d200000000091121a87800b464b054c00c608878240008bcb880686c2050442c3c743878878407d50c03,
mkSt [w2,w6,w0,w1,w66,w5,w4] 0x2b60cb662360de9f44de8101010101165954d65495060b468b0e044b818dc888024080064381c3c54507479879409408001d58a85,
mkSt [w10,w2,w6,w0,w1,w3,w67,w4] 0xa58a970b5a1940c0e992224218f0a387ce1c302962e0c40f03c445411100c1814807408381d391cc86050206c4c002479c76550b82,
mkSt [w2,w6,w0,w1,w3,w5,w68,w4] 0x292946329ce51841f082d6c5ad694a92941c38686c5450b84840340c88802c08443c2024100140a00,
mkSt [w2,w6,w0,w1,w3,w5,w68] 0x132de7c172dd4391ea00000000099223a88000b464b054500c3888442c0800bcb8c08024206c3c78686010747a47a007d50c83]
set_option maxHeartbeats 0 in
noncomputable def ptopD7p4 : List StD := [
mkSt [w116,w2,w6,w0,w1,w3,w5,w4] 0x26b92a2b4c1294190841de73b9cd62d4941c20b4b0b88874386c54685000241c443c100c8140980,
mkSt [w2,w6,w0,w1,w3,w5,w355,w4] 0x2fbaa8a2a269a48a081e8205966165964925124903860cc1d38691c54506c4840340c88802c08bc443c24100076148b81,
mkSt [w2,w6,w0,w25,w1,w3,w356,w4] 0x2d7b5ed583e9394a528c1ee6b16a5254a4a5d02054443ca44d681c1814dd60887408b4b00060506c2540b80,
mkSt [w357,w6,w0,w1,w3,w5,w4] 0x1a2de7c172dd0a90e800000000079221bc7000c4b464b054b8500c881c44802c0800bc2438203cc06c786810747c47c007d50d03,
mkSt [w358,w6,w0,w1,w3,w5,w4] 0x122febc982fd0b10e80000000007f1dbbf6e00b464b054b86c500c388844802c240800c0bc203c1c78606810742307c807d50d03,
mkSt [w2,w6,w0,w359,w1,w5,w4] 0x123464bf8efd0b14218000000009111443780064b0b454b86c500c3888442c0800c0bc8024203c1c78686010740947d407d50d03,
mkSt [w2,w6,w0,w360,w1,w3,w5,w4] 0x292a46929b65173dce731ac6318a5a94a4a0203854683cb8501c0c88242c0860b0446c80100140a00,
mkSt [w2,w6,w0,w361,w1,w3,w5,w4] 0x2719c2719363073dce731ac6318a5a94a4a020c45468b8501c0c88242c0860443c6c80100140980,
mkSt [w2,w6,w0,w1,w3,w5,w362,w4] 0x272039518424e6b18d6a10413c13491454a03944b468b05450b84044880cc0743c2000781001d40981,
mkSt [w363,w2,w6,w0,w1,w3,w5,w4] 0x1cd731cd5c96b5454a521d04210f7358b520b83478601c546850000874243c4420100c8140900,
mkSt [w2,w0,w1,w3,w117,w7,w4] 0x1a5140d8988b601a5f58974d5705575252555492434606494c0bc54b8247438340c44683c500418c7fc78c80001d58885,
mkSt [w10,w2,w6,w0,w1,w3,w117,w4] 0x1821419250415040c85449001e28a79e69820610c0000740438201c546850dc0c24443c4c8081548801,
mkSt [w2,w6,w0,w1,w3,w5,w192,w4] 0x2c54a8e1c5268d27386128a30611210070d182458a9224402060bcb4b07c38000c443c507488802c280420546824108047a150b02,
mkSt [w2,w6,w0,w1,w3,w5,w118,w4] 0x50a0d99ce5800200142a32b00e810460e84224098780389020b4b0b8dc340c44543c5088802c28046824101c82482004950a03,
mkSt [w2,w6,w0,w1,w3,w5,w364,w4] 0x273035b26322d5c20b58000000095292940060b4b0b8bc0c443c5088802c2804385468241083007d40982,
mkSt [w2,w193,w0,w1,w3,w5,w7,w4] 0x868092b00b214840064c063b000010c960191a50691803890c4545c0c443c5010742404f83418c83882004918684,
mkSt [w87,w2,w6,w0,w1,w5,w4] 0x6b2c0cb9686d861a2aa268629227a17864b0b86c88802cb4540c44bc60f81074680020381c3c5078247d548c81,
mkSt [w2,w6,w0,w1,w3,w5,w365,w4] 0x2f7abe9474e6f6b64d6c6307b9ab5b16b530f8cc20b4b0b8dc1c443c5088802c280434600c5468241140b80,
mkSt [w10,w32,w2,w0,w1,w3,w7,w4] 0xa0c6021630710182c0891e2448e1ab058a1220283041e08783024c400546810743834500c60443c0418c81550802,
mkSt [w2,w6,w49,w1,w3,w5,w4] 0x2721c7e42321dec71fdec18181818181414141554146068e044503418140c24087400643c381c541023001c01088c08000488958987,
mkSt [w119,w2,w6,w1,w3,w5,w4] 0x135b1ab935b58aad92469cba32e80e5b2850b864606c88207880c0b8bc542c745068443c1c0c0038241023089150b82,
mkSt [w194,w2,w6,w0,w1,w3,w5,w4] 0x1cd731cd5c96b5454a521d04210f7358b520b83478601c546850000874243c4420100c8140900,
mkSt [w10,w29,w2,w6,w0,w1,w3,w4] 0x26926cb2cb09a4ca8b24a92a2690e3e201e7326165050fc30782c60443c243938e0bc6d30c800902074e41c54681058d48c81,
mkSt [w2,w0,w1,w3,w72,w7,w4] 0x2251011ec8dee422601eda8a9c88da94549656d4528640c94547c504424742c381c3410783c04683fc8b404401d58904,
mkSt [w2,w6,w0,w1,w3,w14,w13,w4] 0x2e02b8e1c5468d28389400b0e152893d1c2982c50a142c54a86c1d34bc84f9083400443c4c80742804a40d1c205468240448bd50b82,
mkSt [w2,w6,w0,w1,w3,w7,w56,w4] 0x264890c183058b163080f8a305861e3460b14244081024401060bc1d786c3400443ca48074043810205468248c07a150982,
mkSt [w6,w0,w88,w1,w3,w5,w4] 0x211f89a2211f9cc9059cc141414150d297079284c14642054807c743400081038683c1c44240c8cc0108c80088c40ad58886,
mkSt [w120,w6,w0,w1,w3,w5,w4] 0xf6b12b0f6b48a2ea4449ae92486cf97365cb86454bc6c5038882044802c24c03c6078680c1c1074002308d150b02,
mkSt [w195,w2,w6,w0,w1,w3,w5,w4] 0x1ac6adac5418a4c52b81da73a9ee6b16a49c34b804381c54687cdc0024443c0c20801140880,
mkSt [w10,w59,w2,w6,w0,w1,w3,w4] 0x248a49a48ac922aa87a879e9a48a04de01a6165a859103080c4443c4c2439391c6cc8201c1000605468bc748e948b01,
mkSt [w2,w6,w18,w0,w1,w5,w7,w4] 0x289806189165a259452051429e75859440e49038e00f860b0b8b4006c343c50448880740438681054247d548a01,
mkSt [w2,w6,w196,w0,w1,w3,w5,w4] 0xa3cb8e2c3ca831e54a009e38692a00a743802050810244018b4b07cf838c01c34543c1000dc887480f404c468b844249008fd50b82,
mkSt [w10,w2,w6,w0,w1,w3,w14,w7] 0x24e8b62e6318c83dcd6294a5a9400010000119d00d68443c50807405bc6054681024f86d40900,
mkSt [w40,w2,w6,w0,w1,w5,w7,w4] 0x2098069a91862262078b69850e5943804104904103860b0b83800343c508880b44474f86c6810542490d48981,
mkSt [w2,w6,w0,w3,w5,w14,w80,w4] 0x22580742a5070e06526911a4c6d20c4128e1a3058b180a50b064b06cb8f83c1434445088742c28050868200c54241091091c91950b03,
mkSt [w40,w2,w6,w0,w1,w5,w14,w4] 0x264890d09c866c22335e0c62f609ca284e50a1e0480fb03e50386cb8f908003c100c8880b44454746820502492490892150983,
mkSt [w40,w2,w6,w0,w1,w5,w4] 0x65f65b95f6e37d48597dc49b64d59758bc6c60682cf81c44100c00383c507478242092548901,
mkSt [w2,w49,w1,w3,w5,w7,w4] 0x22611f18d8cf1c1a4f18d5859795958193810181914f8601c681454b850007434b0380844103c03c04488c56c93001d58886,
mkSt [w119,w2,w1,w3,w5,w7,w4] 0x246b4118d8cd66246158d2928348d296449b56d652860b4640cb0942478b854502c743800343c4468100489093456c01c04558a85,
mkSt [w194,w2,w0,w1,w3,w5,w7,w4] 0x2728a9504a5ea421c841e6169cec5994941c0cac1cb4b0b87860085468507434003c44100440893940982,
mkSt [w29,w2,w0,w1,w3,w7,w13,w4] 0x24e9782029c706800d3000032802c12a90002070060f8104c787438443c04349c60546888404405510703,
mkSt [w29,w2,w63,w0,w1,w3,w5,w4] 0x102cb0a2a2c4141628980e4448081e3818d023000c14080090b4b04cc018143074782cdc443c0461301c1054680c0088458403d50b03,
mkSt [w10,w29,w2,w0,w1,w3,w7,w4] 0x826056c1c98b7460b7b9ac58d49408233003074782cac08546804381c9034006010443c40857940902,
mkSt [w29,w2,w0,w1,w3,w5,w14,w4] 0x1b8a8a284c49222280901e2848edb801e9d7a042015a746701c18b414b030b8f874782c443c0c0490340054681001c5a057950a83,
mkSt [w10,w2,w0,w1,w3,w7,w121,w4] 0x2839c24b8c57011ce7381ee319ac40e111006000783c4474902c3808989434502468540c100406d40a01,
mkSt [w2,w0,w1,w3,w5,w7,w58,w4] 0x3e053e6481cd1a468001f4c00198045cc000a148051c00603420b45c0cb05450b848400824103c9044042c06806404950983,
mkSt [w2,w0,w1,w3,w5,w7,w58] 0x20a6641b1b111d59515b5c0890470d4017148000000602064089438545890242c34b83c040c44105004809405401c01558985,
mkSt [w2,w0,w1,w3,w5,w7,w101,w4] 0x2861ce726c4d07bcce6b18b5b1884184841c38341cd4b468b05450b8484024100c443c00042c00c17d40a02,
mkSt [w52,w10,w2,w0,w1,w3,w7,w4] 0x1835092a0c14923dce434c31048c5a92839830282438600854e82c74340004443c1000c16140802,
mkSt [w52,w2,w0,w1,w3,w5,w14,w4] 0x328c32f6ad26c94a32942108554f7358b524381c18b46800b050b80508082054e81074340cf81424443c2d40c80,
mkSt [w10,w77,w2,w0,w1,w3,w7,w4] 0x1e387901e383870e1c64d0b120cc96162419402189101c1c38680c542860000498941075c1ac34085001494950802,
mkSt [w122,w2,w0,w1,w3,w7,w4] 0x2215152012151e1e0d1e1c8e8f1c8e9090911890800f8647c8098940454683424440c003c609c94c8840502e158884,
mkSt [w2,w63,w1,w3,w7,w13,w4] 0x20251511634d601e0f0d5d01801b5310180f0d480b08444643cc1c02c540dac604c789c682404107fc9580448e095405558906,
mkSt [w59,w2,w1,w3,w7,w13,w4] 0xe610a66cc7bc72d99a55a017a500295000018f868341444240c049c643c380054107495c04405550803,
mkSt [w2,w0,w1,w3,w366,w7,w13,w4] 0x12f16e340a43a4c202a0b244805a938a61e61871818dc6034b4b09c546824740c38443c042e08d510782,
mkSt [w2,w0,w1,w3,w14,w7,w13,w4] 0x2e5acc0b304799613db78d92c876a848010990c4069025366834f8100c5444683c24749c045a096055c8f40442e118606,
mkSt [w2,w0,w1,w3,w7,w56,w13,w4] 0x3100291092032081c21c720c2ca103085185146141038109c00546824740c443c049642e110602,
mkSt [w2,w0,w1,w3,w7,w56,w4] 0x20dd8d535964e20e0d60c0de194a02dc1017481406494389c340844242c54000c783c687410045a496c5a056096805558906,
mkSt [w197,w2,w0,w1,w3,w7,w4] 0x23094f5120094d1e494c431c53605c5b0a4b5641124f8689c74389894502550541034440c3c0497456000097005558885,
mkSt [w0,w88,w1,w3,w5,w7,w4] 0xf65446edcdc07ae9ba64c999a600591000098601c64083454247c2c741038940c3c44680495003c04550903,
mkSt [w120,w0,w1,w3,w5,w7,w4] 0x246b411ec8cd6624615eda829d48da94548558d452860b4640cb09454b8504424742c3800343c786804108d097856c04401d58a85,
mkSt [w195,w2,w0,w1,w3,w5,w7,w4] 0x2728a530421e93b9c9399a1319ac5a9283980cc41cb4b0b87438003454687c24dc3c10440440897d40982,
mkSt [w10,w2,w63,w0,w1,w3,w7,w4] 0xa388a51241ac7b9ac585473a82928c4400468544cc401c1ac5074383424600c10443c044088e140902,
mkSt [w65,w0,w1,w3,w5,w7,w4] 0x28678159190da2205d9916c2db9716d252c5951252cf860b46414b094b8545024743800343c4468041078077c0940442e001d58a06]
set_option maxHeartbeats 0 in
noncomputable def ptopD7p5 : List StD := [
mkSt [w115,w0,w1,w3,w5,w7,w4] 0x1cd5411ed8cf641ce15ed41cdb4ad01412cf58cc060b464b094540cb8782460003c3468447450042c9807840942e005158985,
mkSt [w2,w0,w1,w66,w5,w7,w4] 0x2665411adacf60145d5ad2104f4cca1656c758d6564f860b464b0945424740038dc3444b868043c507987940942e001d58985,
mkSt [w10,w2,w0,w1,w3,w7,w67,w4] 0x2626241e1d092200e09e8c1a18070c8202160b02961404121e220c020600c3c144454104c7438bc98949c240050340498833879c76558984,
mkSt [w2,w0,w1,w3,w5,w14,w67,w4] 0x137b56931a651524cf1b5cd6ada04a00801c38dcf820bc18b400b010b84c54680c2474145034443c0479d40b81,
mkSt [w2,w0,w1,w3,w5,w7,w68,w4] 0x23083dee4a52d4210c4ad65525063180731838003420b4b050b8546824740c10443c0476140881,
mkSt [w2,w0,w1,w3,w5,w7,w68] 0x246b411ec8cd6624615eda105d58da1454c556d452460b46400b09454b8504424742c0c383468783c04107607a00942e001d58a85,
mkSt [w2,w0,w1,w3,w5,w7,w118,w4] 0x7805e0a7074ee06af001990012a548a56c00a40605230060f81cb4b050b8105444683c2474340418c09482004918784,
mkSt [w69,w10,w2,w0,w1,w3,w7,w4] 0x14e8a693ea45f9df54c9072ea61d8302438600054681074340c9c443c0418c81500782,
mkSt [w10,w59,w2,w0,w1,w3,w7,w4] 0x183c791203c64e091638d0e1c0cc96122ca0302189100a38286814543008600c50989404103c4400342412499550882,
mkSt [w59,w2,w0,w1,w3,w5,w14,w4] 0xc9aa514c1ea611c311da769c0c22c62400bc18b414b01024f820443c50040c340054687404540981,
mkSt [w2,w0,w1,w3,w7,w123,w4] 0x19f1f1d514b66241f0b631ba10b491c1a150d481306494c4b80c60340844742c5400247868103c048c09a004496496803d58986,
mkSt [w2,w18,w0,w1,w5,w7,w4] 0x10a1036cda5167119b4250f89225c9172e60b0b0b8f8b4503c2c040c7444340060687810247d49a805550903,
mkSt [w2,w196,w0,w1,w3,w5,w7,w4] 0x1a4888a14404891e28708102870d012c50910183860c183860c41cb4b07cc03834443cb87404f8685410242e000150902,
mkSt [w10,w2,w0,w1,w3,w14,w7] 0x11c4c59674952241c595e2220595e0e8ece8b56969d0c4ac7874549468f82c0c2434603c4450100455c6808bc5609ad58985,
mkSt [w2,w0,w3,w5,w14,w7,w80,w4] 0x9260b2401221e2080de141414061e181a161816981010101202921000c6414b034b44050b8542474f908683c4410049109b091891d58984,
mkSt [w40,w2,w0,w1,w5,w14,w7,w4] 0x213c04e0190510863414b182e14592142c59219000111a60500c38f8b050b86874b4544404343c102490c92490950803,
mkSt [w40,w2,w0,w1,w5,w7,w4] 0xd60827af66b59115ec170b5eb86a0169160c0b00cb8606874f84434082c0400105078383c249b492550982,
mkSt [w19,w78,w2,w0,w1,w3,w5,w4] 0x1ac6adac8c231735eb539ac5a9204000000050b8783820443c2c0434601c5468100c0140880,
mkSt [w19,w2,w18,w0,w1,w5,w4] 0x9ddcb4f59dd3945cfcf94ee24066f19b162a4bcf8381c7478343c500c5408602c102444206800049a89d07d550a83,
mkSt [w2,w6,w0,w1,w3,w5,w367,w4] 0x27203d514a60f721ae710ec188125b14941cc038b4b05450b82088443c2c0c74006078681001d40981,
mkSt [w6,w368,w0,w1,w3,w5,w4] 0x1edd87a01edd934753535886d198831456c994551086420547c8034082c2438683c441c0c74a140100ac014008a1158806,
mkSt [w369,w6,w0,w1,w3,w5,w4] 0x112de7c172dd4a0fd20000000007305fb96ad8b464b054c0b86c5038884480240c00bc3c7c20601c7874681023038401d50c83,
mkSt [w2,w6,w0,w1,w3,w5,w198,w4] 0x224400e204068f1e3860c180c10000000000b2450a1024400060b4b0443c7c0c8880742804b83854682439404550882,
mkSt [w2,w6,w0,w1,w3,w198,w4] 0xe21b391121ae5c5d700000003e70d19a45c0064b054a43888444c0c803c201c787c686024a2004439550903,
mkSt [w2,w89,w6,w1,w3,w5,w13,w4] 0x264a06f044648d213c98ec1886801812569c84838894043e403860b4b0547c3c104c78e888740c04b8244468044a2411550983,
mkSt [w30,w2,w89,w6,w1,w3,w5,w4] 0x1b76c1b75d970aca93945a98a5ee69d8b5245435cc4840b880681038207cdc5024c0d0442c3c0c1c7540b80,
mkSt [w2,w370,w6,w0,w1,w3,w5,w4] 0x2919c99173db281dac7b80d62d484210942118b46854dc7cc078b0100074881c38b80c443c2404540a01,
mkSt [w34,w2,w6,w18,w0,w1,w5,w4] 0x292a708885206ee91835a9603000a4950730386c50801c68540074103c44202418d08701,
mkSt [w2,w6,w0,w199,w1,w5,w4] 0x91364d98ef2437529449712092486de052428f8203c2c340cd82408601c5000364a442a801401000d18686,
mkSt [w6,w0,w199,w124,w1,w5,w4] 0x19ef62ee9036fc33829f48722447e84b51511060f8203c245450381c446c2c000c2a8364a44010a4ca5001518707,
mkSt [w10,w200,w2,w6,w0,w1,w3,w4] 0x22a22baebacb2cb24aa899c92281f71a01651049040500c7868246054b02008743938e06cc870e4443c10001c1e548b81,
mkSt [w2,w201,w6,w0,w1,w3,w5,w4] 0x260a951260044f98007431c007001a300088e1298609240808bcb45cb0b80c1c547c88102c08243c802044004c402d50982,
mkSt [w10,w202,w2,w6,w0,w1,w3,w4] 0x2308d294ac6149b66d6ca30a39ac5a9294a568508118546810007439391cc81c2060443c4c246d40a80,
mkSt [w10,w2,w6,w0,w1,w3,w56,w13] 0x24f7b9cf8c1ee4a5294b5a8435aa5316a4a11810605468753864bc0024c44c443c380c8140900,
mkSt [w2,w6,w0,w1,w203,w5,w4] 0x8af3d6cf8f22a299b469b21b488cf523660b0f854c0bc6c0c388820803c2c08504460781024741c68009a89d150b82,
mkSt [w371,w2,w0,w1,w3,w5,w4] 0xf5d12a8f5d509ae92447b2a22c6cf9b366cc864c0c87828e420540c08746068443c2c381c30002409431150a82,
mkSt [w2,w372,w6,w0,w1,w3,w5,w4] 0x26d9322d5b90b5410a53dcd62d474a0e739c20b4b03438c854687c008844741c3c100c788140980,
mkSt [w373,w2,w6,w0,w1,w3,w5,w4] 0x1ac6adac5454a4c1294a1af4210e6b16a4a0b83478601c5468500074243c4420100c8140880,
mkSt [w2,w6,w374,w0,w1,w3,w5,w4] 0x24f93a4f6c5ad831ee6ad8b5ad685210941c204c385468501c0c88742408443c106c800140900,
mkSt [w204,w2,w6,w0,w1,w5,w4] 0x65f65b95f6e37d68597dc39b64b5d450bc6c60682cf81c104450380c003c747824209a948901,
mkSt [w375,w2,w0,w1,w3,w5,w4] 0x1821dfb1521cca10e645925e2b1000000000c860b464b0b8308c28542c0c087400c0bc20681c2444383c1009407c00d50c03,
mkSt [w2,w6,w0,w1,w3,w5,w376,w4] 0x2930417252a307a5cf7b5a5188146156a4a03944b4b05450b80c88443c2c0874c0200078681001d40a01,
mkSt [w377,w2,w6,w0,w1,w3,w5,w4] 0x247a281279a71a68000000030c30c6002d65121403060b46854b810746c443c0c00243878b0508807cb0948902,
mkSt [w2,w6,w18,w21,w0,w1,w5,w4] 0x1f17d2519ca3073dce731ac6318a5a9294a010c0bc68502054340c8880740839783c441c240140a00,
mkSt [w378,w2,w6,w0,w1,w3,w5] 0x1af263000000000017d08f30000511e00000a0b4b0546c0da88880f87864c179ccdc003868e8241c20443c746023818c04550d03,
mkSt [w2,w6,w18,w0,w205,w5,w4] 0xf9ddb55285547c9e9449cee54480f9db640c0b0f97c6cb80c88203c2c08c4646844241cc0787410006ac12452950b03,
mkSt [w2,w6,w125,w18,w0,w5,w4] 0x10a75a4f08da485381c8a53a4487109f2c70d0b8546c500c88202c800950443860246878103c1c7400b6c1246ad50b03,
mkSt [w30,w2,w6,w61,w18,w0,w5,w4] 0x1448885944278a1e0068e103468c141c38c0e2c50901004071ccbc5468340c80381c50dc2410c03c002074b6cb6950902,
mkSt [w90,w30,w2,w6,w18,w0,w5,w4] 0x2935c9668c1a97bd08439600350c5a80940021ccd40c348838dc6938401874c0443c101c0024b7940a01,
mkSt [w206,w2,w6,w18,w0,w1,w5,w4] 0x1ac6ca72734f24c5294c1ac5bd2e6b16a4a0b850346024f8203c2c440c7479f438681c100140980,
mkSt [w207,w2,w6,w18,w0,w1,w5,w4] 0x20182012040612e01400dc1e1c1c1c1a041816144212d00100c00c0a020340c60682c7838c8440824103c1c00528b7c6ac01158804,
mkSt [w2,w6,w18,w0,w208,w1,w5,w4] 0x3478d10f0048023c0387a24000743078b1424c0106083870e03cf8206c001844607428040c68241c6acb8852811518784,
mkSt [w209,w2,w6,w18,w0,w1,w5,w4] 0x1ac6ae4b734eb7458b83dac4210e6b16a4a0b86d8060f8206810540c744400383c241c5140900,
mkSt [w2,w6,w61,w18,w0,w5,w4] 0xe4ecd3ce402d72b41c1931222d82e5a205aa0bc6c0c3888202c803c08505460106824741c006acb6c9a950983,
mkSt [w90,w2,w6,w18,w0,w5,w4] 0xa0e607172454b152450a1324447d09f007cf8b8b46c0c882c4408b03cf8bc18502038746068101c7800246ac52950c02,
mkSt [w2,w6,w18,w0,w1,w5,w210,w4] 0x2692280091865c61a01b69951419451440e49038e3061381c68b0b8b410500c88807408383c2024006ac9a948982,
mkSt [w379,w2,w6,w18,w0,w1,w5,w4] 0x267165245228e254e80e38e79e78c30c69859500e3060b8b41c8868f8203c1050440c743438b000249a948981,
mkSt [w2,w6,w380,w18,w0,w1,w5,w4] 0x24109511c4682e210078e1a0000a162a509121c4078c183050201044f9386854340c18888074083c1c2400528b8d50902,
mkSt [w2,w6,w381,w0,w1,w5,w4] 0x1081839d781d8840cac8ac0e74879081b248b0b8546db8500c882080e8682c08f84438246010741c78006ac124c2950b83]
noncomputable def ptopD7 : List StD := ptopD7p0 ++ ptopD7p1 ++ ptopD7p2 ++ ptopD7p3 ++ ptopD7p4 ++ ptopD7p5
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ptopC7x0 : levelOK ptopT ptopK ptopP 6 (ptopD6.map Prod.fst) ((ptopD7.drop (0*64)).take 64) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ptopC7x1 : levelOK ptopT ptopK ptopP 6 (ptopD6.map Prod.fst) ((ptopD7.drop (1*64)).take 64) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ptopC7x2 : levelOK ptopT ptopK ptopP 6 (ptopD6.map Prod.fst) ((ptopD7.drop (2*64)).take 64) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ptopC7x3 : levelOK ptopT ptopK ptopP 6 (ptopD6.map Prod.fst) ((ptopD7.drop (3*64)).take 64) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ptopC7x4 : levelOK ptopT ptopK ptopP 6 (ptopD6.map Prod.fst) ((ptopD7.drop (4*64)).take 64) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ptopC7x5 : levelOK ptopT ptopK ptopP 6 (ptopD6.map Prod.fst) ((ptopD7.drop (5*64)).take 64) = true := by decide +kernel
theorem ptopI7 : LevelN ptopR ptopT 7 ptopD7 := levelStep ptopB ptopW ptopQ ptopI6 (chunks 64 ptopD7 6 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact ptopC7x0
  · exact ptopC7x1
  · exact ptopC7x2
  · exact ptopC7x3
  · exact ptopC7x4
  · exact ptopC7x5
  ))
set_option maxHeartbeats 0 in
noncomputable def ptopD8p0 : List StD := [
mkSt [w24,w2,w33,w0,w1,w3,w5,w4] 0x1f1dc7e01f1ddac71bdaca870bd684c000000000014181818181814146420445018140c0804683c00541c106001800c00001401000800558807,
mkSt [w6,w33,w0,w9,w1,w3,w5,w4] 0x252389a62523a04907a05d495fa75b50590d90469754890ba686955203c205480442c101c700c00747c78086c24606802801001402402000958986,
mkSt [w12,w6,w33,w0,w1,w3,w5,w4] 0xfe14de20de15f0ddf5f1c8dc95c8700000000001a968fd75681948483c545074008c24880c08201c607810806803c00803801003401c03158887,
mkSt [w2,w33,w0,w1,w3,w5,w7,w4] 0x224f10311c6ef782895eae76984d86371290570081b8942600499a00000000180c3c6c5450a4003490242c04086078681006004c00004806c04401c01560888,
mkSt [w2,w6,w127,w0,w1,w3,w5,w4] 0x2a232926242300c0c0c0c0c0c0c0e040c0c0c0de9e985a451856d480060b468b0442c0c008880107408706438201c54243c07404407001158a84,
mkSt [w2,w6,w0,w382,w1,w3,w5,w4] 0x277251dc507655260ec0a0451c2c4a247982412090482012c11da5628b149824204468b8100c8c80882c2408003c54601c507409c01409807c07808808408c02c0800200096098c,
mkSt [w128,w2,w6,w0,w1,w3,w5,w4] 0x3c66ed434660a142850a142858562c3ea0142850a14283841460b4b0548c3c000c241c20443868740a40440a001c03008118786,
mkSt [w383,w2,w6,w0,w1,w3,w5,w4] 0x230f61c41470f6718e04c1569320ac5539ac470260a9ccc4411c0982aa348204203c542c0c3480100074502408c4bc786801409c0b402c0b00ac0a800960888,
mkSt [w2,w6,w0,w1,w3,w5,w121,w4] 0x12e89c35248e85b0d9d04661b0c30245b01d44070381c0e003880000000019c1c78b4b0b8c844103c00080c7424885468502009c0600c002c06c0c401001c00960989,
mkSt [w98,w2,w6,w0,w1,w3,w5,w4] 0x3c96beadbcba963632ae28401aac6a14cca284d220d4c24a84d2248001c54b8443c0c0024b00860108878680d804403c01006c0d00d40140600592078a,
mkSt [w2,w6,w51,w33,w0,w1,w3,w5,w4] 0x283ca12873e7131c3a94da3405409a3c30e003068c033000c250e8c81524407020b860786854501c0c8c108880043c24446c2c0802c0e150a02,
mkSt [w2,w6,w51,w0,w1,w3,w5,w4] 0x1b07ba59da711b104a156a601c22369a503de0e5b23bddeeb0741ad2c20038dcb4b0b8546c0c8820448050682c6078083c24101c0f00880840680e40ec0e80100080440e160a0b,
mkSt [w384,w2,w6,w33,w0,w1,w3,w5,w4] 0x182c60a182ca942a549c3a5121482220408204e1d2890a78e1a3058a1200406450b860786c0074043820443c2c0c802454681c10080080e550a82,
mkSt [w385,w2,w6,w0,w1,w3,w5,w4] 0x20ed623b148ef67191dacc5512dd4ca531a448e361284ca408238d84a13401c4205410443c6c088000740c241cd468d00e40140fc02c0f80100f400960808,
mkSt [w2,w6,w33,w0,w42,w1,w3,w5,w4] 0x2e54b8080000562a5089324008909f12060d13478d003868c210e2491222386020e0d468b844d0601cdc0c008c80d810742404786c2c0810402c10150b83,
mkSt [w43,w2,w6,w33,w0,w1,w3,w5,w4] 0x1648580800089022007cb9d031471a1c007183e5ce8c0a509010c208040038605450b860786c001c74043c0c8024442010080b802c10150903,
mkSt [w2,w6,w33,w0,w1,w3,w5,w4,w44] 0x15c8c60c5a78f2b5020427407802338345933468e1a3468c14285868b26407020b4b054b8e460443c1c0c008c8010740478682c246c080140e150b82,
mkSt [w10,w2,w6,w33,w0,w1,w3,w5,w4] 0x2092a03a6481511e3880d1e381019a1c38718405cf1c08509002024385000c58b4b054b860786820008c74041c082480443c100c06c01550a02,
mkSt [w386,w2,w6,w0,w1,w3,w5,w4] 0x3c39b9b571498dd1c98542022dad6cc1c1c1c1e8c201c1c1c1e0ddd841cb468b00070042c087460203854e807c11411010c1080ac07000520788,
mkSt [w2,w6,w0,w387,w1,w3,w5,w4] 0x2a23e9e62423c1818181979797978141818181801cd89a95d8818181860b468b0441814ec8c802c2408006438201c54743c11804400407808000c02158a87,
mkSt [w388,w2,w6,w0,w1,w3,w5,w4] 0x230f61441430f6718e04c15048254ca571ac470260a94c12411c0982a93449c41c685450343080082c0c881024e420b4b007c12409c12010c11c08003000560889,
mkSt [w2,w6,w389,w0,w1,w3,w5,w4] 0x3c32bab5757282c2ce896c504e8941c24242425898a05062a168a622060b4b054c0f074240c0020bc7868881141300440a800409c12c1281340ac00d2078b,
mkSt [w2,w6,w0,w1,w3,w5,w100,w4] 0x461655fdfe1e222615fd191879de3845b414de25d92434353ca518e41c3cc844500818143024100400685420388814c11414016015415000d58907,
mkSt [w52,w2,w6,w0,w1,w3,w5,w4] 0x35721611d5ce10ed4e09c0c0c0c0e8e4654e09c4c010614e09c4dcd8460444c50882008741cf854e82c16810c16414016004405800520688,
mkSt [w390,w2,w6,w0,w1,w3,w5,w4] 0x3c3a7a75f1ce6d2d0e49c10101012924948e51c90102848e41c9211c820b468b0b85024087460883c547cc800c17008410c08816c0441480040e52078a,
mkSt [w2,w6,w157,w0,w1,w3,w5,w4] 0x200f97cb81c0d94b31972e603884d2415b2205039442d910713896482a60416020b4b054b850102c0c88d42468006ce41880f400411418418017c17800d60809,
mkSt [w24,w6,w0,w9,w1,w3,w5,w4] 0x240e68b401e0e638b44ac510381c0e070281c0e07039618407038d80ea24101020b468b0548c0074882c7080602438441c3c02004419400400819000c18d60908,
mkSt [w12,w24,w6,w0,w1,w3,w5,w4] 0x2608693441c05682410cc6404021ec083201c0e0703b518ea15891882052110860b468b8003cf0088c807444205054241c38b001c1141a400c18c1a003000560988,
mkSt [w24,w32,w2,w0,w1,w3,w5,w4] 0x2a23a9a62423a0e0c9a0dcdec59cc8c0c0c0c0c15ac0c0c0c0d6c152460b468b044b88c290500ec0c006438201c3054243c1a800007811401007d58a86,
mkSt [w24,w2,w0,w1,w3,w5,w7,w4] 0x3c794225193915e1d5d9f488b15921ea6e6a5a5652445d415915d0820f834c09c288c78680854b02c0010e401c0000481ac1401b016004407d20789,
mkSt [w24,w34,w2,w0,w1,w3,w5,w4] 0x22105828d1885559bccaab4443a0b0481401da265622cd509148954882303a4510b4b8241c687cf40c8d0c0054b0382c2001c0001b41b804804417807d60888,
mkSt [w70,w24,w2,w6,w0,w1,w3,w5,w4] 0x284c900010089022001ce85188549d0b601978e74294064880602107021860006054b450b8486c3080291408743c1424b064441010c1581bd50a03,
mkSt [w24,w2,w6,w0,w42,w1,w3,w5,w4] 0x2a48a0080000532444610180078e870a68d193b1d296000cadd0e1490006386020b4e0d468b8d038145080283c2c087424b06c441010c1581bd50a83,
mkSt [w43,w24,w2,w6,w0,w1,w3,w5,w4] 0x2c60b008000a1228000870903940ed130829e03b44828a60a011820804040000541c50b8482808743c20441013804810c1581bd18605,
mkSt [w24,w2,w6,w0,w1,w3,w5,w4,w44] 0x302e2c04042a0202161808081a1820012826181624001c1a2220141e001c1a181614121003820ccb5106c30786828e4c854b02c0874240060101c443c07c00400c17958c04,
mkSt [w10,w24,w2,w6,w0,w1,w3,w5,w4] 0x30062e041a1c022c1c222a0a1c1a2c2626242218201e0a1c1a1816141210060402012600118b4b910308c786828e454b02c0874381c24002060443c1007c00400c16158c04,
mkSt [w12,w31,w6,w0,w1,w3,w5,w4] 0x200f5f5c1a0b41818b4195d5d555d4c181818196819050475a5390c1420b468b074f008708844605438241ce818c0101c01c401c0ac00558807,
mkSt [w2,w6,w152,w0,w1,w3,w5,w4] 0x3a754e690e7570ce6d69148e494500000000000001c0c0c0c0e4c1010205450443c7024081060881c786803c1d000409c1cc04801001c07120709,
mkSt [w16,w31,w2,w6,w1,w3,w5,w4] 0x2821272422211999991980000000000141470158d69254451252d041060b468b0440c7c2c08f0b810706438201c54503c00c0101d401c00400958a06,
mkSt [w2,w6,w0,w1,w3,w5,w102,w4] 0x2230701ba1d06863104cee880bddeeb860b5822670c341a3011389d304150a443860b8440c3c507024091cc854681088001f41e42001fc1f001c1f801160888,
mkSt [w391,w2,w6,w0,w1,w3,w5,w4] 0x31763221f1d2026d520de8c54a09c8c24542426482425e42425882544441c4c0c70f8c82c7454e8082003c20c10c2081e420001c0ac00520689,
mkSt [w159,w2,w6,w0,w1,w3,w5,w4] 0x241198cc1dee397235072e75984c522712284c2392b910460a088e40e9411a0420b468b050b8400c247c7460883c2c5408c801021408410c0882100ac01c1ec0056090a,
mkSt [w392,w2,w6,w0,w1,w3,w5,w4] 0x212f73cb81d2d7509e44ee1601e42ec660a44f23720ac522083c95c82a108a442044b0540c2c1080341cf8d46824500003c00422c22822422001c21c01160809,
mkSt [w31,w2,w6,w9,w1,w3,w5,w4] 0x2821272422211cdedd1cc181930186c0c0c0c0d8c0c1414141414150460b468b044b8500c247c2c08746438201c10543c00c01023400801c00558a06,
mkSt [w31,w6,w0,w9,w1,w3,w5,w4] 0x281d6764221d5858595840000000205111111104c000000000001640060b464b0106c440c242c0874003c38201c54886823418c0440ac01158a05,
mkSt [w31,w2,w0,w1,w3,w5,w7,w4] 0x1e3258ab982c7650284eae6843e0b0e86c02050c504021900814014100803a44601c380c443c0408e8745834b0b870f8005403c0142401e420023c1f801d60908,
mkSt [w19,w31,w2,w0,w1,w3,w5,w4] 0x262651ac42424544ba4921984ba53319849a5d2490c8200eb26009424b94caa420b06804f81ce8340c00241070385444c8083c11400c18c2002482441f80701e560989,
mkSt [w70,w31,w2,w6,w0,w1,w3,w5,w4] 0x23407c6130c34e071460d18040d1858f58ad91a16393200c70c031808a0458006054b41c34008024b02c7464107044c80c10c03c24d50883,
mkSt [w31,w2,w6,w0,w42,w1,w3,w5,w4] 0x3044b80ec440762a50992221c38e203870f1c171e2da00669cb8f16b00284e8020b4e0d468101c4434140c80243c2c0874d070f8e8c8540010c01024d50c03,
mkSt [w43,w31,w2,w6,w0,w1,w3,w5,w4] 0x3058c00c818f182c2091c240890ac99b09ac5abc76c250970019030e10080000383424c8542c08743c70f81044200c1dc10c01024d18784,
mkSt [w31,w2,w6,w0,w1,w3,w5,w4,w44] 0x1d86e489571c3a9ac34698131f2a54f91225836ec23c3782c1b7604c7a4167020b4b0340c7868252c60c854e82c08741070443c001c03c21c00550b03,
mkSt [w10,w31,w2,w6,w0,w1,w3,w5,w4] 0x15929c3a544150898f0c9162c0ef9f3b6ec17ab484c7a00e7019824385067c0cb4b054b8887868240060202c741c70443c100c03c20000550983,
mkSt [w12,w2,w6,w9,w1,w3,w5,w4] 0x1d5f1d601d5f1add5b1ad88959188ac0c0c0c0d6c0d4494714410292468541c5000f07c70643c381020442c0c01425000801c00558805,
mkSt [w16,w6,w0,w9,w1,w3,w5,w4] 0x2b67075a29671065490862c74d0ee0de5d4b1a594ad2474d124116d4c20b0541c2cf00c343c04700074807c780824bcc0680142540ac25800d58a85,
mkSt [w6,w0,w9,w1,w3,w5,w15,w4] 0x2866a41163615ddfdddbd04a8a814bd119030d57d52853001353cb070c0c81c78b468b054747c10006070448c040c2c2002c27027c01027426400d58a07,
mkSt [w39,w6,w0,w9,w1,w3,w5,w4] 0xc25733c02c35778be00ef8a04c64f0001a00c257183c500117095c62d158ac4b054c0bc447c3c8820240874348c0c701c782c68006027028804428c27401c28401560b08,
mkSt [w11,w2,w6,w0,w9,w1,w3,w5,w4] 0x3c772fc0848e0403c671427b805d4acd501468000021600400052940003a648020600c8070c8543c7c080074441c2c2a410c01c2a00e400402d18787,
mkSt [w11,w6,w0,w9,w1,w3,w5,w4] 0x2c077abc8280f7444c0ee8848401ef200044080f7902022004803dccce06830020b4b080680cc854247c083428c08844742c1c3c60002a02a425c0440082ac2b001d60b08,
mkSt [w74,w2,w6,w0,w9,w1,w3,w5,w4] 0x16d4c38956d4e6d607914ee4158ec048424650400462d646525e044d58165452400e4cc10c08558782475543820443c682c0c0060547c1c2bc10c2a42b02b801d58986,
mkSt [w26,w6,w0,w9,w1,w3,w5,w4] 0x28f0323cd48f258c91c07197911e0655712c5ae130ac496408238cc4b1949208203c5480442c1034280c25540004747c1cd468082a02a40142c002c2c42c801000d60a09,
mkSt [w2,w6,w9,w25,w1,w3,w5,w4] 0x27e15fe423e15c89df5c9109cb4b00000000001a800181874199979482068b054b47c0c70240874b80038501c442c3c12400c2d00802cc01c02158987,
mkSt [w32,w2,w6,w9,w1,w3,w5,w4] 0x2a232926242320a087208000000001800000001e9d41414141595651460b468b044b8240c7c1000742c706438201c50543c02018c2d419800c01d58a86,
mkSt [w2,w37,w0,w9,w1,w3,w5,w4] 0x22ef423c188ef63091c08066991dc87661ac80e140b0216661238d04ca149848203c54442c100c0470087c60741c78680007801402c2d82dc08002000960888,
mkSt [w22,w2,w6,w0,w1,w3,w5,w4] 0x241ba398201b9e1c1b98000000000017574b8b554001414141400100020b4b0c0b8543c8c7460bc2c4424381c685007800c00830407c02158906]
set_option maxHeartbeats 0 in
noncomputable def ptopD8p1 : List StD := [
mkSt [w22,w2,w0,w9,w1,w3,w5,w4] 0x229fc5e1455fcc4481c15ac4ddcf58cc4489c75654d24483c34192c28203c54442c3024700c087c607478681c0007802002c30408001400d58887,
mkSt [w22,w2,w0,w1,w3,w5,w4] 0x4d573298a46cf2f8843e5f0a773b644ed74b05832164b26860b4b0b8308c240444280c3854201c682c74000dc02007804401c00c31030408000807d6098b,
mkSt [w2,w6,w0,w9,w1,w3,w5,w7,w4] 0x209401164c925608921e1400110242209951cc88815480010c8881995404910c080084848f8542c606c78687431404018c02001c00c27004401520409,
mkSt [w2,w0,w9,w1,w3,w5,w7,w4] 0x20ccc06b146a6c4b141f8e564824d82504b60906c52b6000c9449b0525901a24f8b0547c6008443c747034680c00782c0202643282700142e005027431428c04431c01d6080d,
mkSt [w19,w2,w0,w9,w1,w3,w5,w4] 0x24a5914c522b0928894120a73099f316631444a4918ac54c884a8651018431e020b054442c7c100470340c08746078681c0027034402021818c26428c34027400d6090a,
mkSt [w2,w6,w0,w9,w1,w3,w5,w4,w106] 0x8c906c719a6db4907002418018144c522178500e01a40d61200c0ce1a1806141000ca0b168840cdc38c01c44683c2474700820782c003480402b001c02000d58986,
mkSt [w34,w2,w6,w0,w9,w1,w3,w5,w4] 0x2c171e58746b4283862142038080800000156121529d00326010880e0034406168bc7854687c2c0074c01c35004002001c2a000c04518587,
mkSt [w2,w6,w71,w0,w9,w1,w3,w5,w4] 0x20178e420069100f86d588d710bab11ab0140141871024454a4407ec013200d07d511c6814381c4474080078602036829410c0443600ac25d18707,
mkSt [w2,w6,w9,w1,w3,w5,w13,w4] 0x26276931de2e37683460cf740a190c0744395ca3623b558a71328d84e1158914381c44b0540c3cb824087570602c7000bc786827037026418c28c36c27401160988,
mkSt [w55,w2,w6,w9,w1,w3,w5,w4] 0x2027984cc2032988c68131a380c5f250889c60cf9288216276731266cc6332983c55701c78847c10747034b8602c684420000c2703740ac01c12428c2743780440156098a,
mkSt [w2,w6,w21,w0,w9,w1,w3,w5,w4] 0x16059785575d58d60791641e061222201e1c12001a05030713010a0a1816158f400e4e0f02c10c0bc547c381c44683c7408017878602038012c0442a037c0ad58906,
mkSt [w76,w2,w6,w0,w9,w1,w3,w5,w4] 0x35592235e1d934200201f46018103c35a1989081b834201c302c058800215d95800c08040500c6068247d541c7844e83c2c007439c12c0441242b038c18c01120788,
mkSt [w2,w6,w0,w27,w9,w3,w5,w4] 0x25c78dc24dc1a625e381610ddf9d0916d9c58016d7024dc7944a5304c6420542c44507c340c247008741c683c7800600143a025c08000c2b000958987,
mkSt [w2,w6,w0,w27,w3,w5,w4] 0x225b27864a21ab193c3d62899843d5c8ea2c9e1aac4250802c6c440c7868748438201c0860503c240018c2a02703a400c3a00840100082f16088a,
mkSt [w38,w2,w6,w0,w9,w3,w5,w4] 0x250c32418490038a9220af56a3a068046a98490c358a9468824c08c0e150a208207c4410340c788070b0682c60741c00543c01408410408000c3a825c00960908,
mkSt [w2,w6,w0,w8,w9,w1,w5,w4] 0x21e547c247c16221cb419ec7cf5ccb989bc5401898d047c9564194c483cf8202c50340c247008747c4454681c006001426002c36408000c00958907,
mkSt [w2,w6,w0,w8,w1,w5,w4] 0x2120b5ca04d14b202dc14cef08a415e0fa18165ca4735100b0f8b42c6c3c0cd874bc0854382044501c246068000dc12418c01415826000c02c28001000809160a8c,
mkSt [w2,w6,w0,w1,w3,w5,w162,w4] 0x16d4922c8002455028546a834582cc6553cc0024198e82c8170a11645a430cc1c107c0c242044783c2c8c0854687400bcb809c02c08808400008027426400c3bc0096090b,
mkSt [w170,w2,w6,w0,w1,w3,w5,w4] 0x2126b35c82133b3b424d6208b425f6e038154b28b929d56a15051ac4a79029645468386c443c00748c101c78b8b4887c0cb0603c800826407c00027401428c3c40803c16098b,
mkSt [w2,w6,w0,w48,w9,w1,w3,w5,w4] 0x2a1509222825144801000026242200da201f1a1c1a1618031600161614080a0612001002020b0bc543c8444107c340c6080740870781c682c003d03cc2a400958a84,
mkSt [w2,w6,w0,w48,w1,w3,w5,w4] 0x2f079b4c6eb13902522731030221731063c0250b98842a00a07c1e480a054a8020b4b0bc546c3c0c882c087c448168b87860746810001c3cc07c3d033437c0040800083d434c2b160b8b,
mkSt [w75,w2,w6,w0,w9,w1,w3,w5,w4] 0x1694879216949e46018150a41590a20ea0058e800e1e061c021a18040016949201108e8008450346078247020443c2c0c547c741c00683d81043d02a42b000958906,
mkSt [w393,w2,w6,w0,w1,w3,w5,w4] 0x214f60d31434f671869acc5512e84c2551a443456228cc440b0d0181283001c420547c443c340c74502480786810001c3d00140840880003e002c3dc08000c0096080b,
mkSt [w2,w6,w0,w9,w42,w1,w3,w5,w4] 0x2c1745400000002aa8a6160401410120242340209e181c03401a801816040c1400121002020e0d46884459c1034140c6198247408783c702c1c003ec1043e829402d58b05,
mkSt [w43,w2,w6,w0,w9,w1,w3,w5,w4] 0x181b594000001a180140ce2017401e0c1c0340010c1a181608d4120200048a90000e8c800841034601c7824703c2c0c44747c20003f43f025c29402d58805,
mkSt [w2,w6,w0,w9,w1,w3,w5,w4,w44] 0x281a4a8a835414260a801a1801411090981750a21e9ea0075e801e001a180a14120e06020b07c10340ce4601c4468242c74087870003cc84044003fc2b001558a05,
mkSt [w10,w2,w6,w0,w9,w1,w3,w5,w4] 0x1c46a20ea0071c1a01814a9a198b1e029a098300081c1a18161412080010068e800a82800b4b0106020786824701c3c7c2c0044740c41040c27840827401558886,
mkSt [w2,w6,w394,w0,w1,w3,w5,w4] 0x261f6562201f5adcc95ac0c0c0c0c00000000000011698955694d454860b468b044b8108c80240c6438201c5074543c41400418c01c03158985,
mkSt [w2,w6,w0,w1,w3,w5,w174,w4] 0x1d70801399370664b2e10f675821b69b65aa556380b29d5689442212c8745a01445438b83c500c448c0810687820740012408043441c43042042c01c4280040156080b,
mkSt [w176,w2,w6,w0,w1,w3,w5,w4] 0x355e0e19cdf22d0d5e19f48d6a29c924655e19e50884615e19d508904605410008820443c2c241c0c3843c10c43841c08043401c00520688,
mkSt [w395,w2,w6,w0,w1,w3,w5,w4] 0x3e758a794a75b0ca55916c8a45a944e44a55914cc4828a418160c49c4206854500c00807c2474443c2d44dc44812408408844410c44008001c0052078a,
mkSt [w12,w2,w6,w0,w1,w3,w5,w4,w396] 0x797a41417a212179421190715130d58c754d2cf01181604121cce0098561412100e0a078e85034f0743820443c7c0c0024101c546812401c01018c44800558906,
mkSt [w12,w2,w6,w0,w86,w1,w3,w5,w4] 0x2ca2c92ca02b289332eb9ff73871c71fcae4a60347b2baa98081e601034f03820443c2c0c807454681c0001000444d10783,
mkSt [w2,w6,w0,w86,w1,w3,w5,w4] 0x2d32aad49e933a0022674b790465d44728400402a8342200907cba92c906d240e4b4b05438b80c88442c08683480205078103c74001c44845437c45c45801c45000444c01160b0a,
mkSt [w12,w16,w2,w6,w1,w3,w5,w4] 0x1d5f1d601d5f18c95918c0000000001a9d5b1a98d69449471442d24006854bc5000747c24643c381020442c0c01446001c00800558805,
mkSt [w12,w16,w6,w0,w1,w3,w5,w4] 0x3f6d5dc3b6d000000080b92980189725c413151fc578d9a20020b054742c88340c60c0bc7868240012446001c4640ac08118786,
mkSt [w12,w6,w0,w1,w3,w5,w15,w4] 0x26316021e25118501462cd840c046c6850bc1c2366c141027158918d0a103a44c078c8b860745450243c8c103844688820000c46800841c43001c47043401160988,
mkSt [w39,w12,w6,w0,w1,w3,w5,w4] 0x389599965a767171518e68d8c98a695444918e6d68c226020221420486054b82c0c20f0741c38443c088810c03c47447812443401c41c00520709,
mkSt [w12,w11,w6,w0,w1,w3,w5,w4] 0x2a085a2a1268e5404424b247caa552a97c80d82e5653055261688d448087c98420b4b050b8400c5488752409a4601c80c0c8443c1041801c2a40ac47c48010c01044c00560a8a,
mkSt [w12,w26,w6,w0,w1,w3,w5,w4] 0x298d619c27a548618d4262219f5c2241219f5c5a584a698d42565452420b0540c1cd46850742c88243400448010e4383c03c48801c48c45801158a06,
mkSt [w12,w2,w0,w1,w3,w5,w7,w4] 0x107d79498d9da80c5d75b25272466a424e4142426e48524145a841c20601c54b8f03c045834b0740c00384403c04401449441c43043449001d20789,
mkSt [w19,w12,w2,w0,w1,w3,w5,w4] 0x1c248742d9c3082a89470b57bb9db067639144a385aa952e44421e168753b9d454601c78f03c2c04340068103844200c49811443418c03043048441d60808,
mkSt [w12,w2,w6,w71,w0,w1,w3,w5,w4] 0x18241808d8e4c8848690a2201600800e1e0e02ce9c1b191712d413030884869080000e8c055511c3414601c7924743c0c24503844200001041808002d58904,
mkSt [w12,w2,w6,w21,w0,w1,w3,w5,w4] 0x185985185a89081a69081a242041000069879475c41a6165120100010c0bc503478743820443c2c0c25a86054681c000ad48a01,
mkSt [w76,w12,w2,w6,w0,w1,w3,w5,w4] 0x23661b601b661c4604021d25050316220612201f0c1c1a0402181614000752100e0d00000546c60692438207c0c2478e8100074501c443c12418c01c00401158985,
mkSt [w70,w12,w2,w6,w0,w1,w3,w5,w4] 0x3158a40198057289807101c001788e146729d2b384c0021680004000c00008006054b4b83401ac382544440c10c03c0dc49d18604,
mkSt [w12,w2,w6,w0,w42,w1,w3,w5,w4] 0x181618011816012c2a282426160a241222121220121b19071e011d131b191700001413100e0d468bcd0341598f03820442c0c243c741060541c0010c01010449d58b04,
mkSt [w43,w12,w2,w6,w0,w1,w3,w5,w4] 0x2022200080001e1c1e0016181600161286888114029286888110028e0086080c040200000541c50b8483400f0382c243c744420100c41801010c49d58884,
mkSt [w12,w2,w6,w0,w1,w3,w5,w4,w44] 0x28185494a61292a4140a982214120e8ea00e0e0e0119161f071c05001a161412100e0c020b4b0bc3478f0e46144443c2c0c24105468001c03c00444c12558a04,
mkSt [w10,w12,w2,w6,w0,w1,w3,w5,w4] 0x1248a406a220121e880602901414021d101b191615121008060e020c000a0886848281000b4b054b8607868f000e4202c241c443c100c03c00443412558904,
mkSt [w2,w6,w397,w0,w1,w3,w5,w4] 0x261b6562201b5e1c1b500101010101010101010100810101010118d8c60b464b0c0b854248800bc2c20681c443c38504a001c0a800800d58985,
mkSt [w2,w6,w0,w1,w3,w5,w109,w4] 0x20b0500421f06863954cad870054cad8702dc4a65142d961054aa5530550a89460787c543c0c2c2409b0bc68448800b84b44c04bc0144b84b012404560808,
mkSt [w398,w2,w6,w0,w1,w3,w5,w4] 0x3d5e0a39c9f625255e19f0ad5211d128495e19e51084615e19d5108c4203c540c3480b8bc78681000741cc04cc02c4c84a80ac4c000c00920788,
mkSt [w399,w2,w6,w0,w1,w3,w5,w4] 0x20ef623b948ed66191c6c255929c2c1509a448e361294c2408238d84a83091c420443c547c0c342450748010bcd468004d80144d402c4d00ac00c00960808,
mkSt [w16,w2,w6,w0,w1,w3,w5,w4,w400] 0x58b0b265450a284c912182c5102044810203c6841628708013560b1424407020b4b0547c340c80f0c0bc7868500074242c1c443c084d800950b02,
mkSt [w16,w2,w53,w6,w0,w1,w3,w5,w4] 0x263c904c7bf38d181f81120078009a3c56610121cc9738445093664b9222000020b4340c54f0bc78683c10007c2c80c01c440802c0084dd50983,
mkSt [w2,w53,w6,w0,w1,w3,w5,w4] 0x2b45ca64de74fc3b2ea58878046859008300154fc4d9d1c050651b12e7c100d0c4b4b044340c54082c88b820687c1024c07880001c4d80884e80840044e40102904dc0084e004560a8c,
mkSt [w16,w11,w2,w6,w0,w1,w3,w5,w4] 0x1a40a85064068c163c9942604985462c5121000890083c40e1a3058a12200400b4340cf0c8547c24c0bc78681000802c603c1c44082a402d50a82,
mkSt [w74,w16,w2,w6,w0,w1,w3,w5,w4] 0x1ac6adac5498b4d9294d5b15d133945704bdcd62d49400353d24c0bc7810743820443c2c0c8024607c68541c0140b00,
mkSt [w16,w2,w6,w25,w1,w3,w5,w4] 0x23a107a423a11ec9871ec0c0c0c0dcc0c0c0c0dad0989999189780c146820542c0c885010000824643c381cb47cb803c0804ec01c00c0a958906,
mkSt [w32,w16,w2,w6,w1,w3,w5,w4] 0x261f2522201f00c0c0c0dd5d471d5cda9a851a80d94141470154d2c0060b468b04424b8747c00f02c6438201c54503c1144f001c0ac0a958985,
mkSt [w16,w2,w0,w1,w3,w5,w7,w4] 0x263876154e11700a306d6a26020e0a204621cd485e144611cd4841984601cb0542c0c04f074c0347868000444a801c4f84bc4c04f401520708,
mkSt [w19,w16,w2,w0,w1,w3,w5,w4] 0x282581439a63288bc1df0e73289490356b9544a481ab1d6a9452061c89742a1420b054381c443cf01074340c082c04c07868bc005041144c000c0a84bc5004a960a08,
mkSt [w16,w2,w6,w1,w3,w5,w13,w4] 0x264d411be3cde614655bd2144d5bd220604d5be0605e5c475bca58418651c4488c01078b8542c0c2400bc683d7060085080804a80444c04bc01158987]
set_option maxHeartbeats 0 in
noncomputable def ptopD8p2 : List StD := [
mkSt [w55,w16,w2,w6,w1,w3,w5,w4] 0x2099839fc3cbdd434989dadad98dc94e44998dc956ce540b8dc950c48203c0c887874847cf0c06854002cb81c12c50c0444c00144a80ad58807,
mkSt [w16,w2,w6,w0,w42,w1,w3,w5,w4] 0x21686603c5ed56b166a46718ca2d82def725ac5800a4a03c64e0d4699c34140c20d8f0c0bc78100074582c2438441c0810451140c82,
mkSt [w43,w16,w2,w6,w0,w1,w3,w5,w4] 0x1a44680800080d180048f12004869b3220e131a6cc81a84c801081870a042000543834f0bc78681000743cc02c8044200c4a402c51150883,
mkSt [w16,w2,w6,w0,w1,w3,w5,w4,w44] 0x5c62489581c3aa509d39628491a348891224260f1424707003458a1220386020b4b0542c340c80c8f0c460bc786810007424443c1c084dc01550b82,
mkSt [w10,w16,w2,w6,w0,w1,w3,w5,w4] 0x1a92903a24014c16280cc102040d1f2c50e103460b1424407001824385062c00b4b05488f0c42078681000741c80443c2c0c4c001550902,
mkSt [w2,w6,w129,w0,w1,w3,w5,w4] 0xb08872460b0843c411a6747c391a600630000000000180aa84a20c887200000644c601c5411b4388c442c0c20803c24742a051c07c00427051804451560888,
mkSt [w2,w6,w0,w401,w1,w3,w5,w4] 0x25e6627df9b265e182755de1b25d4229e186696c6865e19a4958989885c203c45000c601c2c2408743468005240042a012408452001c01008120789,
mkSt [w402,w2,w6,w0,w1,w3,w5,w4] 0x3a624e2a7a35e24e1de5967219d5986e6e11eda450224e1dc1809844420443488682cc054000c24bc3c742a027053008401c52c0100040ad20709,
mkSt [w2,w6,w403,w0,w1,w3,w5,w4] 0x14282601818190242201914145400340c0c0c0c0c11d5f5941994180cf8b4b8443c8c81b824142054c0bc5074601c781013800c00807c08453958a06,
mkSt [w2,w6,w0,w404,w1,w3,w5,w4] 0x3e727541c1c1fa75316c96752941c1a2650541e0e0c1c1c1d890d0c1c20381c443d84340cb86810240874002a053c10c00854012418c08401120789,
mkSt [w405,w2,w6,w0,w1,w3,w5,w4] 0x3978e418f060a14285c66f1d30b166bd8af5e850a142840af4f8206c0c3cb08880743844541c00241dc0100080442700ad18786,
mkSt [w39,w2,w6,w0,w1,w3,w15,w4] 0x22df112624df2220df121a9cc51a9a80d8c0c0c0c0d6410716564494464e0c0bc54000da02130101c38443c68c8085055400801c00558984,
mkSt [w11,w2,w6,w0,w1,w3,w5,w15,w4] 0x384808aec4be14c44036625c071ac80c8840e71078ec63304000319101bc6008c00c88786820547c08443c1000c801c55c55802d18704,
mkSt [w2,w6,w0,w1,w3,w15,w7,w4] 0x1ea2c01b9b8da01e9cdb991909099900168000000000d492c0c0c0d08c06421bc54100130248c386cc850443c6856405011400c01c0c158886,
mkSt [w2,w0,w1,w3,w15,w7,w4] 0x45208d81bb5dce463b1d9ee354ab958e463034006c730180f8c05434004450600c086804103c38782c00056458005456027005001d60888,
mkSt [w406,w2,w6,w0,w1,w3,w5,w4] 0x20159f9c1a1598161590000000000013535353534000c000c0c0c100060b464b0c0b854246850c82038443c105b001c00800c07c0c158806,
mkSt [w34,w2,w6,w0,w1,w3,w5,w15,w4] 0x38a02934a2082891c12891c003000000030080000bc002a9a279850c078248cc854687c00883c2044100c001c00d10703,
mkSt [w2,w6,w407,w0,w1,w3,w5,w4] 0x22dd456422dd400000000000000001201edd5000001686d7569a98d686420381c4410742408700c60543c68886c005b40081e40100ad58905,
mkSt [w179,w2,w6,w0,w1,w3,w5,w4] 0x3596766035b26c4996605d4996615d52122a4e12260449966041dd520bc541078003c0c5844887420385bc01000841c18c4344305b808120689,
mkSt [w2,w6,w21,w0,w1,w3,w5,w15,w4] 0x40905ca4376421bc5a80444700004378e1a33082d83060c16283e5082038101c44c8543c500c60253010880878682c20005600ac01150903,
mkSt [w2,w6,w0,w1,w3,w5,w20,w15,w4] 0x1a4000e80029070622271a8e0128a28504201f12209d020a091c029c1a180117060e04020c8b4b0547cb80cc0808930443c682c082078100055c55802c00958a04,
mkSt [w2,w6,w0,w1,w3,w5,w20,w4] 0xbc5a97248b5762357a5d1e46c8a9476c3194454a3b6002c06094a88d18340547c0da43c8008c8c044682c50782010880055c5600ac07c5580885c85945685c40100c80096090d,
mkSt [w110,w2,w6,w0,w1,w3,w5,w4] 0x3e3a39f635f1ae29cd0da601c9098ce221d5118cc89e19d5118cc882060b4b05410200c88c01cd4685000245605d402c5cc5d001000c00920788,
mkSt [w2,w6,w183,w0,w1,w3,w5,w4] 0x30963235716e28e4d20d5480120d60c1c1c1c1c1c181dc81c1c1c000c3c1c54c04c1024086078682c885d801c00404806c04401405920688,
mkSt [w2,w6,w0,w185,w1,w3,w5,w4] 0xf07a25399d10a38921f4e138921b4e104ad8901a5802d62a7540e94ea753a9c54b4b0447c0c8c085860342c1c7874000005dc0042640102745e45e028c01c0816080b,
mkSt [w2,w6,w408,w0,w1,w3,w5,w4] 0x22cea1542452fa70b59147970b59147901add8c1a0c8442247230e87251530c0203c54c0bc340c74087868f02c88241c005f012c5ec4c04a801c0100045e80ad6088a,
mkSt [w103,w2,w6,w0,w1,w3,w5,w4] 0x2d6a6e556d29716d6a7165454a4924a1455261604880dd52414c4881410bc440c80c82460547c08206005fc0880ac55c10c03c01c00520609,
mkSt [w2,w6,w0,w1,w3,w5,w409,w4] 0x681449229028780c442786399e6e687bc1823210c41a0e9104a64903163ac4d4b81c440c3c242c108008882054513c78686c005d460803c61061460401c60c01560a09,
mkSt [w39,w2,w6,w21,w0,w1,w3,w5,w4] 0x168aa82889792680092281e69c69a69a59820648009650819200238b4b044bc543c50340da060202c0824881c7868100000403d48a82,
mkSt [w39,w10,w2,w6,w0,w1,w3,w4] 0xf2ceb28d70c26d7242418cf181822000b20dedcd8d0cf08060400cadc854c5680c8ce0bc6c5088442c0860783c1c6810002061856027001558b04,
mkSt [w2,w6,w410,w0,w1,w3,w5,w4] 0x241fa399615f969c979740069b994940000000014114060d8b48800001cb4b054b878685038081060443c2c20882461c0480046200440e558906,
mkSt [w11,w2,w6,w0,w64,w1,w3,w5,w4] 0x263c992263c8901e488901e4800c1a3060c182c103081c3091408180019948802068c01c459c340da4f80874807c603c54c8000ac2a400550983,
mkSt [w2,w6,w0,w64,w1,w3,w5,w4] 0x254476544214f711329ce3211329ce3204ac19417582c964265511e2c86432182068b054459c1c0c887c80087434783c60001240043d062c01063463001c0802b16090a,
mkSt [w60,w11,w2,w6,w0,w1,w3,w5,w4] 0x161c2810261c16141210222422222220dec6c4dac2c01edcc51ac2d81614121000ce0cc00b4b0340da4c8547c24c0bc78680080601c443c0812c0042a401158a04,
mkSt [w60,w2,w6,w0,w1,w3,w5,w4] 0x220eb85be5f2eb69088b649660b076391e2c1601b0c9c978d21116c92001e24820b4b054c00c880875247c60786800bc240446404d812c63c47c63801c6440100ac0056088c,
mkSt [w11,w2,w6,w0,w62,w3,w5,w4] 0x281079b91a4c57884420ef66a0d10ee66a2c58257032c508081895c04214200820b4b0b84468000c8880d9a408c01c543cc87c6002c64c64812c01c59c2a000560a08,
mkSt [w54,w11,w2,w6,w0,w3,w5,w4] 0x1b939ba19b92878588d8df85889e46dd9b888e58c1a19593919183810608038c80824b044687d5010540c203c55c65864801c65c00558806,
mkSt [w54,w2,w6,w0,w3,w5,w4] 0x1a0b096843d9c8d833091aaa83315100253c198a873698ccc0bc540cb034381c746820442c3c08242a066027029865c08401c00560808,
mkSt [w11,w2,w6,w0,w1,w3,w5,w47,w4] 0x2222008610201e1c1c06040e1a1004160d1911160514401406940e8c92000010800e8c80060b468b0b8c80c88e4547c0800c044103c01c55800455d58884,
mkSt [w2,w6,w0,w1,w3,w5,w47,w4] 0x1aadb0016cec665dd1e8a566dcaa2ac65bbed00650b3c1e04b059958cb750260b11c7d44500c60e4443c2c800854c878886810005600ac55800467066856817459403c01d60a0b,
mkSt [w26,w11,w2,w6,w0,w1,w3,w5,w4] 0x852842ac8cd1c7bce3c1bc02a9a339a034c03b18000aa68de680000c34c8547c1cd4685000443c1020082a002c09d10783,
mkSt [w26,w11,w2,w6,w0,w1,w3,w5] 0x312e292c29262365236340000000001c87209e875a964b185656d4410b4b0b86c443c000c64f8e53d5061a420bc501cc05438106800c67401c00400958c05,
mkSt [w11,w2,w6,w0,w1,w3,w5,w211] 0x2a8b716eac256aa825620adf1f1f1f1c80000000000016475a5847144b550b0c0b86c443c000c8064f8e42420bc501c605438681067c00c01c00800558c05,
mkSt [w11,w2,w0,w1,w3,w5,w7,w4] 0x1870379ae4b27971b0da6b941b04e6b919a8d22a32ca8d42024880cb20320818c01c68b00c4404086034b8547c103c0068859468468032804455c03c01d60809,
mkSt [w19,w11,w2,w0,w1,w3,w5,w4] 0x1e6691cb4e066979ac8d25361ac9d2d3600016479299000c93520a5269442210b0607868041c340c0054443c7cc808106986945946902180e455c56811560809,
mkSt [w11,w2,w6,w0,w1,w3,w5,w13,w4] 0x262406c622e0041e06e600cac6041cdc08dc1cdc0e5b1618200c02000116d400ca12100601cb468b00c8878bc540824c080b8c8443c0000455c69c01158984,
mkSt [w55,w11,w2,w6,w0,w1,w3,w5,w4] 0x100966242209501d4806036014034210595e241c1a00181607411412100e08060c020a010b468b03478b8001c54082460bc1080443d440c55c0ac6a000403d58985,
mkSt [w11,w2,w6,w21,w0,w1,w3,w5,w4] 0x2187a01e21878b92100b80d2101f819b9c1a1b9a1a1592181596140e00d210098b400e0c02068340c782c80c8540824103c441c002a00ac6a40103d000558806,
mkSt [w30,w11,w2,w6,w0,w1,w3,w5,w4] 0x214d45a2214d4b440c061f5c03834201441a22181200161587ca1201500401814e0208c0068200c34782cc8540060504410803c1cdc6b06a82a06480044d801158887,
mkSt [w212,w2,w6,w0,w1,w3,w5,w4] 0x281d6764221d601e1d52000000000018dac958d6c00000c0c0c0c1000e4b464b0c0b8548c8074bc5020681c44243c38101b400800c07c6b558a05,
mkSt [w212,w2,w0,w1,w3,w5,w4] 0x499343a8b29a14867b3a9d0c66b1698e17230d8542524164203854b8508c2804b044106834240c1c00741b46b401001c56000c6c004407c0096090a,
mkSt [w2,w6,w411,w0,w1,w3,w5,w4] 0x1edb83a0dedb81414141414141414118c2c598814153555193474745464206c440c6888802408383c5474001c6c40100085600440ad58806,
mkSt [w412,w2,w6,w0,w1,w3,w5,w4] 0x2e159a20ae159c9a158490ea1590d0e55a0da14d4d5c9a15848110cd42034c068381c440c24743c1246c86cc01000818c2a008120588,
mkSt [w413,w2,w6,w0,w1,w3,w4] 0x1d5f2796a415f31482be5d0d43ab2560604495512544a15038443c50606874bc6c2078001c0c2410882a011402c00c6d45600106d001560889,
mkSt [w2,w6,w414,w0,w1,w3,w5,w4] 0x3a223a1e3a355a3e3570c03a3570ed8000000001812a26215cd8800004c1c546810388c443c2c0c802474205606dc07c6d80040480442b920788,
mkSt [w2,w6,w0,w415,w1,w3,w5,w4] 0x25a6a2b9f5f2a5a0c281d9a0f299c269a0c6a9ec6865a0d69dd4949483c2044dc0c601cd82c24087434006e40040882a009c6e001c1240100812070a,
mkSt [w2,w6,w416,w0,w1,w3,w5,w4] 0x38b6467585ae58b0ae698030ae6980e4848e4d8d8d9ca0964998484842038bc54680c88802c240800741c6f401c6ec12c6f001000456004520709,
mkSt [w74,w26,w2,w6,w0,w1,w3,w5] 0x33702b6e2b682525252500000000001e8b609e9edc96475a5864d4400b4b0b86c443c000d4d50602464f8e48020bc501cc05438106870000c01c00800558c85,
mkSt [w2,w6,w417,w0,w1,w3,w5,w4] 0x261b6562201b5e1c1b500101010101010101010100810101010118d8ce4b464b0c0b854248800bc6820501c443c103870401c0f400800d58985,
mkSt [w2,w6,w0,w190,w1,w3,w5,w4] 0x1f2541cc41f30408be5c821088e5282103b15b26512b158a815495222854299468542044340cd0885080080078741c3c3812470c00844818c70871045801160889,
mkSt [w418,w2,w6,w0,w1,w3,w5,w4] 0x261de5e2201dc14141414181818181555547d557554141414140c153460b464b06c440c00508875543c38201c2454687141140102c00080440ad58987,
mkSt [w2,w6,w0,w1,w3,w5,w419,w4] 0xb259a89268d066c8c6033614b164ac66ac6423017b3418a8904a248c3112a8420b454b8386c440c3c502c800888e01c607868100056060c07c71c03c60472472001560a89,
mkSt [w26,w2,w6,w0,w1,w3,w5,w7,w4] 0x3d7300e1d6b60cb1d8502a9a8500018000000729910d12192010488f1a2c0080f8e4b4b054b8806cd4685024443c1000c5d401c0f518784,
mkSt [w26,w2,w0,w1,w3,w5,w7,w4] 0x3df9c2b60e0a15e0147211fd6d5e1565e466462051410c4a46205d4180cac4454b93c046850f8b0100034d40f45d473456068003c01c6047300152078a]
set_option maxHeartbeats 0 in
noncomputable def ptopD8p3 : List StD := [
mkSt [w19,w26,w2,w0,w1,w3,w5,w4] 0x3dfa4a75f4b25dc962756dc88e645d69c88e64614195d8065621521202038b0540460685010340c08d41c0073c0f45606901146047385d400d20789,
mkSt [w34,w26,w2,w6,w0,w1,w3,w5,w4] 0x38d34c30928b20a000000000ba3b21940939cb8c070048e2866170020b4b0b810d4502400801c54687c00c01c0f510703,
mkSt [w26,w2,w6,w21,w0,w1,w3,w5,w4] 0x2c202a1e28262448201e0022201e1c181a1818181816080604140c10120806040b00100e020b4b05438bc443c50340d3c2c60002480101cd468080ac00444801158b04,
mkSt [w131,w2,w6,w0,w1,w3,w5,w4] 0x2611e5e2200bdd5f49c9418181818941414141574141414141400152420b468b0b81018308808244470605450381c3c74401c01000c74007000558987,
mkSt [w132,w2,w6,w0,w1,w3,w5,w4] 0x241923201e191c1a191000c0c0c0c0c0c0c0c0c0d680c0c0c0c0d694460b464b0c0b8540024bc2c20681c443c385074801c0a800958904,
mkSt [w32,w2,w0,w25,w1,w3,w5,w4] 0x28d9c7ea28d9e646e7e6418181818122a4c3e2a48180000000010101464210088800450bc18541408740038683c0c1c442474c0ac07c00012401c18d58a87,
mkSt [w2,w0,w25,w1,w3,w5,w7,w4] 0x2431403c61905889a8ca8c888c1008f871ad9acb60c0580e913b25050234b1d8f8600cb4b00054b868880475606c443c24507500000442e075404876401d60908,
mkSt [w34,w2,w0,w25,w1,w3,w5,w4] 0x2c078a41d6ab4868b44d05599ccc703503c52482812c91480720921cad161a90203c54b888800418140d6c08750d6838b4b00050241c76c00076804801c04477007d60b08,
mkSt [w2,w6,w0,w1,w3,w5,w67,w4] 0x1579b4c4c0649ba814923578c05f22312821c408040201092002a5061541220601cb468b11c4410b80c18156088802408003c6c54507409c75478c08808404876479001c08160b8a,
mkSt [w113,w2,w6,w0,w1,w3,w5,w4] 0x20248240c0c2f828b0490317281530d5628a45288448a512110312062c5528a42054383c50100c0024581cb8b4b0886003c7b001001c7587a87647ac12560809,
mkSt [w2,w6,w0,w114,w25,w1,w3,w5,w4] 0x283c90e223c9c4a5460501e380650c3c7000a800000034000142c48a172848002060b4b06c54680d608880740800b8501c443c2477007c37d50a03,
mkSt [w2,w6,w0,w114,w1,w3,w5,w4] 0x2ac78a41c26d180049a30a04bc1930304bbdc4e681bbddeed073221a0d06021c20b4b01c54b80c88802c08685024600044103c6c747bc37c7607b47707b801c01160a88,
mkSt [w420,w2,w6,w0,w25,w1,w3,w5,w4] 0x3e40e8e3640f323868f98223c04000000160128a8a1450180004c80e01a200a060b4b050dc881c443c0080b854682412437c38c07d18784,
mkSt [w421,w2,w6,w0,w1,w3,w5,w4] 0x2a798e7d4e79b4ce5591704e45bd70ecaa498948e4828e418160dc4006854500c8020087cdc10443c1c240037c1240840887d00487cc08001c07d2078a,
mkSt [w70,w2,w6,w0,w25,w1,w3,w5,w4] 0x2254a0001008d0a9039932600911a15238e1a18606003258b880218901a0386054b4b810601c180d608874083d84148000644450247dc0487d950a83,
mkSt [w2,w6,w0,w25,w42,w1,w3,w5,w4] 0x2054a8080000562a5024f8b03073264c01222127c59a3460b122440014264088e0d468b98410381c18140d60d888740800b4606c50241040487d950b03,
mkSt [w43,w2,w6,w0,w25,w1,w3,w5,w4] 0x22201c1e62201e081c1b0e0e0e040080000018d6008a140a021412000008c6d0000ec00ac1c5460b468140c88743cb80080204450247747d83f004958884,
mkSt [w2,w6,w0,w25,w1,w3,w5,w4,w44] 0x3260bf5cbd4a64e858071e054a13e5c891200008832a5068257ab509142848103820cc54443de0b9681c18140d60808874080060b4b06c502477007c3fd50c83,
mkSt [w10,w2,w6,w0,w25,w1,w3,w5,w4] 0x2613863dfc88e6e03c162d224005001018e04876e70e346011628263c18b001d185460b4b00c8874381c5000242168443cb88076407c40950983,
mkSt [w2,w422,w6,w0,w1,w3,w5,w4] 0x3c66eda346671617180e1c3870e1c3870e1c0070e1c387a40c20b4b054b90474242c6078c068bc5001c7e40787e00ac02000918787,
mkSt [w423,w2,w6,w0,w1,w3,w5,w4] 0x200c77bb99acc75d2e8742a0582c6e2635028140a052a90491088dc4c00410241cb468b054b8f0380c24507460443c2001c1140ac09c7ec10c7e800c7f00300056080b,
mkSt [w2,w6,w0,w1,w3,w5,w117,w4] 0x24a3a19bdbc7de1e9d9bd881998ddea4578195de4c908e9383c88e82838601c3cbc44b80100888074500c691c54248087fc81481080c11478d58907,
mkSt [w69,w2,w6,w0,w1,w3,w5,w4] 0x1eb187c41dee387239470876089470875a2884a4823950a4114a8e10e7430948443c1cb8a40c3080bc68100074245420f881c0488187fc0ac81401c07d60888,
mkSt [w424,w2,w6,w0,w1,w3,w5,w4] 0x3c39f9f5b591f12d11cd824242424268e8c9c99d02420451cda5205cc20b4b050b8887c00746010546824bc37c18c82c0488280ac01c80407d20789,
mkSt [w2,w6,w193,w0,w1,w3,w5,w4] 0x12108944408108713c8f042048c810020395c6e686b9dcceb26106224a25105cb46844b81100888074205450dc0cb06cc42407c84483408408883c84811484160909,
mkSt [w32,w2,w0,w1,w3,w5,w7,w4] 0x3471422e5a7269d5f1da7834716e69f9110d1a51cd0465415a55c2110380c34443c00dc3054687404b8c485000004884c7fc01c18c81407d20709,
mkSt [w70,w32,w2,w6,w0,w1,w3,w5,w4] 0x1c3498301887121a10766db9c8e9203c08913bb36dd82c509c603108081c0800b41c308824c454b01000743c0cbdad8464448004818c85550983,
mkSt [w32,w2,w6,w0,w42,w1,w3,w5,w4] 0x223ca80e83c07426488901e38704c78b3001bb0607162c387c98f16a0024407cb4e0d468381c45843088d83c1000740ce8c4bc542404818c85550a83,
mkSt [w43,w32,w2,w6,w0,w1,w3,w5,w4] 0x1a181a00c406201a18080ac4d8cc1ed01a1c021010cadad8c1141210c0c4060e080c02000383024bc54681000743c0cc4b84420807f404818c85558804,
mkSt [w32,w2,w6,w0,w1,w3,w5,w4,w44] 0x305cb038754142a8309d39a305868d4860b22427cf103c40801b868c162848803820ccb4b1e06c308088c4bc5468100074500c601c443c2418c85807d50c03,
mkSt [w10,w32,w2,w6,w0,w1,w3,w5,w4] 0x2a3a0a6e295cd399cd906305294f339ac5a928188a708118b4b0308824c45468100074381c0c20b860443c8018c07c81540a83,
mkSt [w2,w425,w6,w0,w1,w3,w5,w4] 0x2422201959595e1c0e19410101010101010101010141010101011680c60f8b4c0b8e83c008824bc5420101c38445086001c08485c00958905,
mkSt [w426,w2,w6,w0,w1,w3,w5,w4] 0x35c9cd9a35c9b1ece99619e4c59ce08202021cc20499ccc980144481420101c4835003c387c24c844081582a086804411427086400520688,
mkSt [w2,w6,w0,w427,w1,w3,w5,w4] 0x28262625e5c3c181818181818181810181818181de995b535941818f460b43c181500ec88802c10240800f838201c745487004401001c08486c08158a07,
mkSt [w2,w428,w6,w0,w1,w3,w5,w4] 0x3bd79bffbed5f3622dbf9465d1d5e6c40c0c7377a91aa93c44642044340cc0bc5488802c240874002a087427087801c1140ad18787,
mkSt [w29,w2,w6,w0,w1,w3,w5,w4] 0x20a39348e0d0f94b394b258050285218050c54a290c2450431028a430000280c6054b8484001302c90241c507438443c01c89810c89457858c1140448840056080a,
mkSt [w77,w2,w6,w0,w1,w3,w5,w4] 0x2dd52ba2dd5c16eab80810204081020408125040810204010464c020542824103844683cc8508a401c8a089c00918685,
mkSt [w34,w2,w0,w1,w3,w5,w7,w4] 0x3672422e5525ea51a5d5a24cddd50d864885d50988c20241d5118cc880d10443c6c109c0054687c74045600008b00488a88ac04401c07d20689,
mkSt [w2,w6,w0,w1,w3,w7,w13,w4] 0xce4801d8985a220de9d80dad880c0c0001680001093474b479340c00f83dbd1c54104c007480a46438bc6c2478688b811405418c04478d58906,
mkSt [w2,w6,w63,w0,w1,w3,w5,w4] 0x396e4a6e16366cb15a562c815a5600c00000002a0161a546460c8080020544cc16088800dc1ac102c1c248dc12c8d88e08d411401c04458520709,
mkSt [w59,w2,w6,w0,w1,w3,w5,w4] 0x36b74f82eaf0c183060c94306a5312bf3819e060c183410a186038b03080502444546c683c748f00448e80108ec8e408118687,
mkSt [w30,w2,w6,w0,w1,w3,w5,w7,w4] 0x3968011310d37685e33558a62b400200000084c45316a344001061d15e3000b8f8c454681088443c502474c0b86c18c8f855c8f404483518706,
mkSt [w10,w2,w6,w0,w1,w3,w7,w4] 0xa49dfdc5c29e6621fdc25001fdd23204c1fdc1a0500c111dc505110454c51050e4443c2c39e5bc246c6074207810806890418c00c40827033856158a07,
mkSt [w2,w6,w0,w1,w3,w5,w14,w7,w4] 0x100811a001a5714956312c6871ad4c504901f1150c01c01000000000d0a8a0f0342ca000b4b0b80c6c3444543c508880740468102490855c04807c5a158885,
mkSt [w2,w6,w0,w1,w3,w5,w14,w4] 0x45c0323108565e0f1388c763ea2cf41e1b01856621b1e2ec5025988bc5018454b90850f888443c742078800c6c2c68102455c9140806809100888bc00890804401c5a16090c,
mkSt [w213,w2,w6,w0,w1,w3,w5,w4] 0x3a2a39ea39ddb631dd15ae05dd1994ea05c9098ccca621dd1994c20c86c104c0c38f81c54687c007424205608b004892892c04401c07d20708,
mkSt [w29,w2,w0,w1,w3,w5,w7,w4] 0x2833793928d48a534450f0a78045cefa78104c2071528562410101c54a100024f8601c145450b848402c3c5834b000903874441089807c00058c57857089404403c01d60a0a,
mkSt [w2,w0,w1,w3,w5,w7,w121,w4] 0x10f2a14c401209b459ac569bb1d8e576bad42a1572ad96e0050a5504000000000602078940cb85468507490242c0834443c041056004893c04405406c01c01560a08,
mkSt [w52,w2,w0,w1,w3,w5,w7,w4] 0x107975720e1a11c9d9ce11052d4e09e4a8a54e09c51060414e09c51c8601c449c280408743400f854e82c94404894014004416001c07d20708,
mkSt [w77,w2,w0,w1,w3,w5,w7,w4] 0x1f224159d9cde01f1c59d00f1a4bc601171301010101150d81010100c60640894b854280074380c344468503c108a48a089c01c07c05401558887,
mkSt [w2,w0,w1,w3,w7,w13,w4] 0x215f53d19b8d99580b1d8500d21b9811560d178a08038f854443c24c00c6034006874789c040008b856004427068c05558807,
mkSt [w2,w63,w0,w1,w3,w5,w7,w4] 0x1a9077b9a5d2892b2510ee9323510e492a19006872495000266209c723062010601c540c7410dc683560c1adc024042c8dc0008d48e095404403c8d801d60809,
mkSt [w2,w0,w1,w3,w5,w7,w67,w4] 0x174198ca8140992011685a928152a5a5aa89a4c2550502b41001c854843a9c8f80c60b414b094100054b86824756034443c045056075478c2e032827004898476404401d60a0b,
mkSt [w69,w2,w0,w1,w3,w5,w7,w4] 0x63057aba050486ba1c8e28622d18a2843948c4551419cc8114881450873a188601c443cb8309c0068107404340c54f899004898c7fc04481401c07d60808,
mkSt [w59,w2,w0,w1,w3,w5,w7,w4] 0x2463015bc9cbe01e5d1bc11901810112085317d201011441810100c10f8606814345430240c041064389400443c748f08e88e412401c05404558907,
mkSt [w2,w21,w0,w1,w3,w5,w7,w4] 0x1b2a98a9248c6684a060ac62cb45ca464080da2056320410a9189952c80388c41cb1789c0c545060246810342c7874040056068001c99c8c096803c99804560889,
mkSt [w30,w2,w0,w1,w3,w5,w7,w4] 0x3915026a36223131092a112c6d2a110d248c9a0d0c80c461020101188f85468b84474345024c41004b0dc8348f89709a432855c04403c12520709,
mkSt [w10,w2,w0,w1,w3,w7,w4] 0x10c95f5cdc2966e41f5c22e01f5c1a0012d35cd2d2c54c450ac08443c2c389894340c6000747804106890440856033827158a05,
mkSt [w2,w0,w1,w3,w5,w14,w7,w4] 0x19400051e8167b2d150a87455328950a2d369808771a1094da602c04664552409454b8f80c243c2c50344478687404105a055c9149101243280149088bc04401d6080b,
mkSt [w213,w2,w0,w1,w3,w5,w7,w4] 0x3a3631ee1529ee11a9d5a60ce1d50d860885d50988de0201d5118cc880c60203834109cf80054687c74045608b004892892c04401c07d20708,
mkSt [w19,w2,w21,w0,w1,w3,w5,w4] 0x299fcde027a3de0da5e00013a3e0011e0d8fc41c1c195b87e1595957420b044543c6074340c0978bc2c241c10780068049c08c037c6909689bc11558a07,
mkSt [w19,w30,w2,w0,w1,w3,w5,w4] 0x39324e7509326d0cb26d1d1ce25d1ce90c82410120d518064511a0d182068441038502404340c001cb0dc9cc9709c883421855c1149c418d20709,
mkSt [w105,w2,w6,w0,w1,w3,w5,w4] 0x3a0e061a0635f22e3515de260909e09e060d19d44880060d19d4488142054101c4834dc383c7c244408c856010c9dc0449e01140e400520708,
mkSt [w429,w2,w6,w0,w1,w3,w5,w4] 0x241923201e191c1a191000c0c0c0c0c0c0c0c0c0d680c0c0c0c0d6944e4b464b0c0b8540024bc1020681c443c38509e401c0f400958904]
set_option maxHeartbeats 0 in
noncomputable def ptopD8p4 : List StD := [
mkSt [w2,w6,w430,w0,w1,w3,w5,w4] 0x36724672466dda466d29c2066d29c0e6464d0dcd4d5e625509d8484e0203854680c88802c24080074bc56037c12c9e80449ec01c1140ad20689,
mkSt [w431,w2,w6,w0,w1,w3,w5,w4] 0x3c3eed6342e0a142850a142859593246b8162050a142d1941420b4b0886850dc2444c45474381c3c9f40440109f083408118786,
mkSt [w2,w432,w6,w0,w1,w3,w5,w4] 0x261b6562201b5e1c1b500101010101010101010100010101010118944e4b464b0c0b854f47424bc1020681c443c38509f801c1b46b400958985,
mkSt [w111,w2,w6,w0,w1,w3,w5,w4] 0x260f89445e0ef870341d0e704824903704a4442481b9850400109206e11410101cb468b05450b8484000380c247460443c202c01ca0010c9fca040441142b800560989,
mkSt [w2,w6,w0,w433,w1,w3,w5,w4] 0x2821a7a42221814141414141414140c14141415e9e9b1d159b0141510c4b468b0440c88807cd02408006438201c54743ca0c04401001ca0808158a06,
mkSt [w2,w89,w6,w0,w1,w3,w5,w4] 0x220da853e1d0da60904742804824120959000163a1401000805026830610480060b468b054c16c8824800c7c20bc78e87454ca1c04412ca18768a2401c11438c0ad6088b,
mkSt [w34,w2,w6,w0,w1,w3,w5,w72,w4] 0x23c704912434081fa43871da438d01aa4c8853030ccc303069603549911e006968b4b0b90c88601c54687c740c3c4410248b007c69150883,
mkSt [w2,w6,w0,w1,w3,w5,w72,w4] 0xf47019226c6644200cf369446daf06181e010076320602f85cb5d8c80581c46054c07c503888c84474e0803c0c1c2c786810240806900085608b0a34044a3001ca383fd60a0b,
mkSt [w34,w2,w6,w0,w1,w3,w5,w13,w4] 0x201ec090061cce041ad00000ccc00000010000000d140214c8140000000012908e8c0a0883968b4b1700c88bc5468b80074443c2478c8b004418d58804,
mkSt [w30,w34,w2,w6,w0,w1,w3,w5,w4] 0xe347b2ddd3887a94a0000000c171c251628000754a546082813e6a514004c00b8805468101c445024203c7418ca3c2a08f404483518606,
mkSt [w2,w6,w0,w124,w1,w3,w5,w4] 0x1ad2d5da96915ad5c1429ad5cd4e8d22ddc560c48d1ad5d142824d0480c34601c785008002a025c0aca40014a48a4401008400c0092040b,
mkSt [w6,w0,w124,w1,w3,w5,w4] 0x36aa95824269769da142729589426e46958d424d09c602c74443c2488841c3400500c2a025c00c0ac270a44044a400100852068a,
mkSt [w81,w2,w6,w0,w1,w3,w5,w4] 0x160635f215c5a62de9a56215cda1509a15c59d504c9a15c581504c8101c64b848100c3c38207c0824442a0270a540840ac01001c00520688,
mkSt [w81,w6,w0,w1,w3,w5,w4] 0x1e0d0876c1dccb087bb95a8b83b8d56836541dcca9428118c0bc5468340c38801c20447c24083c742a0270354a540840ac01c00560808,
mkSt [w2,w6,w0,w434,w1,w3,w5,w4] 0x278b8d2ba98b278d20c0a5a320df00800000000100199b14d91454548642060c0bc543c0088807c25b414381c4450b9b8742a0a64270a6036001d58a86,
mkSt [w2,w134,w6,w0,w1,w3,w5,w4] 0x2aa2a63eba212aa61535aeb21d2cd5aaa62104959ccea6190c959cc143c202c340c601c7800d850808824682a0a68014a70010080a6c00c0840092078a,
mkSt [w135,w2,w6,w0,w1,w3,w5,w4] 0x3168c418f069a76acd866e1c32a142850a542850a142950a1054206850100c24f844381c7c081dc01008001c27000518686,
mkSt [w2,w6,w136,w0,w1,w3,w5,w4] 0x241f63600c1f5d9d8b9d818189400000000000001a97191557158700060b46844b8008880240c643820505475141c18ca7801ca7c07ca7558906,
mkSt [w200,w2,w6,w0,w1,w3,w5,w4] 0x231d89a01f1d9ac9059ad889039898c0c0c0c0d6c0c0c0c0c0d500c146068e044100c242c7470643c381c545008a880801e401001c00558886,
mkSt [w122,w2,w6,w0,w1,w3,w5,w4] 0x351a466a0632598dae6a24810a4a0da04516520d88984516520d888142054443c0c8074607868b800bca9002ca8c0100804a84c000c00920689,
mkSt [w202,w2,w6,w0,w1,w3,w5,w4] 0x3fbe6fa33aebadd3250810204094ab9e34742050814284921460b438b0b8880074446c545024683c7fca9818c78ca9401c07d18787,
mkSt [w55,w2,w6,w0,w1,w3,w13,w4] 0x2268e0ea2268c0264000184d18d858a42260d000184100d2c11a810106455ec382045391c4c00c874bc801c0c6078683c24124a9c0ac18d58a84,
mkSt [w2,w6,w21,w0,w1,w3,w5,w13,w4] 0x25c800edc477f01fb86e0d69018c01ac203014850b080c50a119c4e7101c387060b43cb044b8c0bc0c888074083854680024560aa004550903,
mkSt [w10,w2,w6,w0,w1,w3,w13,w4] 0x108d252ea20d2c8025222a8e25222826a0252220200012931a9292989d0c568a4e4443c7439391cc82454bc6020784c000c6880aa404456027158b84,
mkSt [w2,w6,w0,w1,w3,w5,w56,w13,w4] 0x2040008b260b180818251606162318201e011d08061414140b14141410040e130e10040c021391c3810b84c54680c88807408bc443c24008c00acaa008158984,
mkSt [w2,w6,w0,w1,w3,w5,w56,w4] 0xa55299a4c464aa408b268a8154af64845570457b24160e52bc14cc306814054388844802c080c203cb8107824bc68740007c004aa85609687a0aac01160908,
mkSt [w197,w2,w6,w0,w1,w3,w5,w4] 0x3d323a3535322d09322d2909161514e52512051090e11d02010114d08bcb4b044100c88381c50dc24742068ab4970ab008855c18c01008120788,
mkSt [w2,w187,w6,w0,w1,w3,w5,w4] 0x20c840b26030f845069d4da612d848281d2042ca44c0e800810b150903a110242054443c0c35ddac6074247868b8001c0100ac02c000264ab8abc27400c0096080a,
mkSt [w435,w2,w6,w0,w1,w3,w5,w4] 0x34d6b6963632adad928e2888eaaa058188c181a5819448d28e21848241c54b800f02c247438443c200cac40ac10cac003c01043441c01c0052068a,
mkSt [w2,w6,w436,w0,w1,w3,w5,w4] 0x200f8f8d4d5f8810119142408f8d4080000000001a5858578756595683854680c8824080050b4b020b8741c60ac804818c76475801d58806,
mkSt [w437,w2,w6,w0,w1,w3,w5,w4] 0xaac96cca1b09988c1532887a150d26832381aac9442c4c80252a651071320c43cc44c0c801c7810bc54685000202c742460ad412cad00048c0044ad803c0ad60909,
mkSt [w2,w6,w0,w1,w3,w5,w438,w4] 0x8db6c2ec0a154d82db6bb1d82df0c51dc2e431122c2de2ab39b8cea2b3990c55cc50dc6c0cb888204478803c2c2408740010681c55cae4ad89c4970088ae004403cadc12560a8b,
mkSt [w2,w6,w21,w0,w112,w1,w3,w5,w4] 0x161c1612161c18161426241e041222201e1c12011a08c6c4d2c0cc0c1816141200101050d997810f8bc547c381c44687408002c6020783c00404437c0ad58984,
mkSt [w2,w6,w0,w112,w1,w3,w5,w4] 0x3d60d176d2fae0514cf6ee12322ede24a944c6c02620514ccac19e048205598447c340c601008741c78680002cae83d00100000ac0143ccaec00c0092078b,
mkSt [w78,w2,w6,w21,w0,w1,w3,w5,w4] 0x182c60a182c992890e012890e8882020401833460f143a7481a3058a1200407178bc503478743820443c2c0c24106054681c000ac01150982,
mkSt [w78,w2,w6,w0,w1,w3,w5,w4] 0x260f89445e0ef874341d0e75289550a70aa4442481b9c4aa09109206e112a8101cb468b05450b8484000382474600c443c202c448af410caf001c0acaf801000560989,
mkSt [w2,w6,w0,w439,w1,w3,w5,w4] 0x2e216d5f292140826b692422215f00800000001c401a5a57471b1656820b478b038c0b854680c882c24080010bc60443c74501cb00048b0437c01d58b85,
mkSt [w2,w6,w21,w0,w1,w3,w5,w123,w4] 0x25cb00e1c477901fb8680d61018c01ad203014850b080c50a101c4e7101c387060b43cb04410c4bc0c8880740978546800248c0aa004550903,
mkSt [w2,w6,w0,w1,w3,w5,w123,w4] 0xb1a0112a8e5745218ab473d0292ae7384aa405513c82411a343d4ce366808054c40c6088c8442c091c80b83c1024bc78680074560aa0004b0cb108c096883004403d60a0a,
mkSt [w30,w2,w6,w21,w0,w1,w3,w5,w4] 0x838888216a01cb56301cb563016281c3468d4880b050a14a0040780c00060a0bc54680c34801c44dc243c002074b142a012c09d18704,
mkSt [w30,w2,w6,w21,w0,w1,w3,w5] 0x33302f0000002c9f2aa89757174016e42320001e9354471c5a4106d44b4b054c551cc6c884480c06578dc0038243c201cf87860687418cb140440ac08158c85,
mkSt [w2,w6,w21,w0,w1,w3,w5,w214] 0x2543e7bb467c4000000174dd9aa580000134d4a890de006200b464b05410c550506c0c3888448179a8f824083c001cc06020786874b1c18c04550e03,
mkSt [w440,w2,w6,w0,w1,w3,w5,w4] 0x2dd61d8edd68a36745762cb3a3a142850a742850a1429d0a1150204450100c2460547c081cb2801008056001c00518606,
mkSt [w441,w2,w6,w0,w1,w3,w5,w4] 0x3a565a365a31ee5a0d4dea6608c9cd625a14d1cd489e5a14d1cd488102038542c0c3480601c786850002409c01402cb2c010080b3000c00920709,
mkSt [w442,w2,w6,w0,w1,w3,w5,w4] 0x2213a18e1e0d9d1d0b8b014141414158d8c788c70141410101015641020b4b0b87c88007444c43854503c24681cb38a0818c01cb3407d58886,
mkSt [w2,w215,w6,w0,w1,w3,w5,w4] 0x1e9699de99ed5e99cd4d2aa5c9490cde99e1510cc89e99d5510cc8824540c34d4601c786850002409c0aca10014b3c2c002c01000c0092058a,
mkSt [w215,w6,w0,w1,w3,w5,w4] 0x4f13839564a62d0c7c958aa4c74998ce554e3650c746019c20b0542c84348874083c60d48000500c1c682409c01400c560b3c0442c001002c0080aca116098c,
mkSt [w82,w2,w6,w0,w1,w3,w5,w4] 0x320a321a322dea2a2d15e2061111d49e060919d4509e060919d45080c1c54b8480c383c7c0824442056010cb4001047c0ac01c00520608,
mkSt [w82,w6,w0,w1,w3,w5,w4] 0x26110985c261cb087c394f2c86c154ac565c0a10a4418198c0bc54340c38801c446824083c7c207412c56010c38447cb400ac01c00560809,
mkSt [w2,w6,w83,w0,w1,w3,w5,w4] 0x3bdf1f5c7a5df9eed4003d29c000000000003bf8ed4a33260020c0bc443c00888024385468741c560b4476804801c07c38d18707,
mkSt [w2,w83,w0,w1,w3,w5,w4] 0x11cf13c7d1cf22a1df1a9c91df1a9d5691cf148c0a0c0bc540c683438801c20447c24083c7400560b4838c7680ac2a001d58887,
mkSt [w2,w6,w0,w1,w3,w84,w4] 0xb49094d4b4924e35116dee1431ede1cdb5916d4120c4bc340c381c4468740850603c20787c4c00560b542a039404558905,
mkSt [w76,w30,w2,w6,w0,w1,w3,w5] 0x377433400000232323002c2b6800231a875e9c9ada985356545312400b4b0546c0c884480240801d0645060c55010c03c201c786838f874b5818c0440800ad58d85,
mkSt [w2,w188,w6,w0,w1,w3,w5,w4] 0x244aa1d39c6f1a830d9f4e762350b4576304564aa4b898a811191a92e262a014205438443c340cbc7869f0d82400741c10c0b5c7c04d802c01008000c4dc0140096090a,
mkSt [w443,w2,w6,w0,w1,w3,w5,w4] 0xe1ba19e1c1b97191797014141414701010101070101010101070100cb468b044b8500c08755060201c2c543cb6011401008001c00558806,
mkSt [w2,w6,w444,w0,w1,w3,w5,w4] 0x2821676422215d1f095d000101010000000000001a96d8d556d506c00c4b468b044b81000888024dc6438201c5074543cb6418c01c07c83558a05,
mkSt [w30,w2,w6,w0,w205,w3,w5,w4] 0x20ed61bbd5ee56708ddacf561adc4ca511a486e760a9c8e6081b8180804119c820b010440c340080d0245c55cc1cdc7412c124b686b02a018c01008160808,
mkSt [w30,w2,w6,w125,w0,w3,w5,w4] 0x33df6bddadcdf9efef9f552239f1da9c343cdbf6a103864668103c2044340c80381c50dc2474682a06b0124b6c18c01008118707,
mkSt [w2,w6,w125,w0,w3,w5,w4] 0x26190574c51e08e89bb11c7288bc11e0e34c35d88b041880b820386c440c3c887874106080082c1c685024002a0270b74114b6c084b7001160a08,
mkSt [w30,w2,w6,w18,w0,w1,w5,w4] 0x21e221e443e24da1c4019b5fe3495b5903c51313135603c0008189530103c2034000c80385025cc54c044dc74681c124b1818c0106ac52808158907,
mkSt [w2,w6,w18,w0,w1,w5,w4] 0x3226f7824da26869ac1d01320a44d2412068460e90040080b0b8b46c3c0c882c0854802038445074687810601c2400b189d0b9003c1146ac7d452801160b89,
mkSt [w2,w6,w0,w1,w3,w5,w445,w4] 0x2954a0296b0e275d5c6e3571d02a14d758cea43116bac202ca4b3d92e464b258b4b0e05460c0dc6cb8894444803c2c2408740c7868101c00560ad807cb9803c010970b9cb9412560c0a,
mkSt [w2,w446,w6,w0,w1,w3,w5,w4] 0x2a2619ba356592195d90ee3149ad1d2a1965a0dc890e19558cd08900c6420340c61dc68501cd8108000242a0ba0ba8ba400c08401000920708,
mkSt [w447,w2,w6,w0,w1,w3,w5,w4] 0x3252455206256e69a55a2245896120c1858182018192460d411848c1060101c440c207c24385408c82a0bb00ac0dcbac08401c03c00520609]
set_option maxHeartbeats 0 in
noncomputable def ptopD8p5 : List StD := [
mkSt [w2,w6,w448,w0,w1,w3,w5,w4] 0x214363215f5d595ac9194340890086c000000000015354511344c4c00b4643c44b810008880240c14b0547c74602a0bb8044bb401d58885,
mkSt [w2,w6,w0,w449,w1,w3,w5,w4] 0x29e1dd67e52163dca1650bdc934b0117d8c35714d4cfd0894f08c8c2c6064b038b43c1c50340d018488802c10240874002a0bbcbc408418cbc001158a07,
mkSt [w2,w6,w450,w0,w1,w3,w5,w4] 0x3b6e89bbb5cdd8ae06dd8ae520cfa194264c9ae649170a144c20c0bc55ac501c0c8880240800742a003cbc80440dc0ad18706,
mkSt [w2,w6,w0,w1,w451,w3,w5,w4] 0x21a25e619d3a621e2a02119d265090edb1c645e9e5e19d0e40ccd085c7868340c3c50601df82c10d80800bd8bd400c2a0bd001408401000920709,
mkSt [w173,w2,w6,w0,w1,w3,w5,w4] 0x128ead5e514d32ad691e66914524e496914d1ce04496914d1cc84480cc0bc540cd83c243820442c082a06f8be00ac080270bdc08401c0052060a,
mkSt [w2,w6,w0,w1,w452,w3,w5,w4] 0x23105240089035032592c0271be1ca231200000000200000b1641d426a4098002044b8500088803d982c24dc141c541074270bf09d4bec0840443e801d60888,
mkSt [w2,w6,w0,w1,w453,w3,w5,w4] 0x22af8743d5c5083bc50ee847ab8970042a315a61861a1186955112086742184c2044381c340d8488803c699cd024087400bfcbf8bf42a008418c12401160888,
mkSt [w454,w2,w6,w0,w1,w3,w5,w4] 0x1b43a12825aac41d094c80985094a90329be9aac404ac5463a129901202298440c38802078d00868119c540024c0bc742a0b4cc04004008270c000440840ad6080a,
mkSt [w2,w455,w6,w0,w1,w3,w5,w4] 0x2e556a7d7a55116a5d10f1b659b19dad6a6520dc99896a5508d09980c3c20340c601cd46850007810808824014c10c0c00c09cc0808401000920789,
mkSt [w107,w2,w6,w0,w1,w3,w5,w4] 0x36524d423569326d6902264d4524e4d24d49022044d24d49021444c0820c01c440c803c247c38c8540809c6480ac080270c1401c08400520689,
mkSt [w2,w6,w456,w0,w1,w3,w5,w4] 0x3bed1fffbefb99d2df003d280380000000003c39ef639426003c20444c10008880240c68547c741c270c1cc1804401c07c3f118787,
mkSt [w2,w6,w0,w457,w1,w3,w5,w4] 0x25dde167e51d63e0815f0be09d4b0117d8c35514d4cfd0894f08c8c2c5c20381c3c4450340cdcb888802c102408740009cc20c2408418c12401158987,
mkSt [w2,w6,w458,w0,w1,w3,w5,w4] 0x1d0781201c4e742c4c8e807a44ca48070122046145984c2708713500ea118a4cc0bc540c388820443c6810086078802c24741c0009c6a4004008c2c0442700ad60a08,
mkSt [w108,w2,w6,w0,w1,w3,w5,w4] 0x126a49de5d8df26d29dda648d9d9a4e2490ddda058c1090ddd8458c24101c440c80b008246054c87c09c0acc3c10cc3856801c03c00520609,
mkSt [w459,w2,w6,w0,w1,w3,w5,w4] 0x1e1dda1dda299dda0d0da5e209098cddda15118cc89dda15118cc881c540c34601cd4685000245d409c02cc40c4401000c00920508,
mkSt [w460,w2,w6,w0,w1,w3,w5,w4] 0x3269ea65e659a1e2591182020202021dde450588c20202191590c1c886038b4b0b88854687c0074248b03fc09c048c48c4c04401c07d20609,
mkSt [w2,w6,w461,w0,w1,w3,w5,w4] 0x172a913b644d0724c514e96024520e9604b6446673318cc6d95a29d2c810898cbc54500c6088207868100800802c241c7409c004c5412cc508c004403c0ad60889,
mkSt [w462,w2,w6,w0,w1,w3,w5,w4] 0x2a0e0d8a1df9aa1dcd887631c5acc4ea1dd5a49494ea1dcd884204d48540c34006068381c502474b4b0dc09c9c4c5c970c5818c01008120708]
noncomputable def ptopD8 : List StD := ptopD8p0 ++ ptopD8p1 ++ ptopD8p2 ++ ptopD8p3 ++ ptopD8p4 ++ ptopD8p5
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
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ptopC8x5 : levelOK ptopT ptopK ptopP 7 (ptopD7.map Prod.fst) ((ptopD8.drop (5*64)).take 64) = true := by decide +kernel
theorem ptopI8 : LevelN ptopR ptopT 8 ptopD8 := levelStep ptopB ptopW ptopQ ptopI7 (chunks 64 ptopD8 6 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact ptopC8x0
  · exact ptopC8x1
  · exact ptopC8x2
  · exact ptopC8x3
  · exact ptopC8x4
  · exact ptopC8x5
  ))
set_option maxHeartbeats 0 in
noncomputable def ptopD9 : List StD := [
mkSt [w2,w6,w33,w0,w1,w3,w5,w4] 0x2c93aad2029b3a8bc9e35174642cf459583d84c6a333d9ccc06812892b70311820b4b054b8501c0c008c8010443860780868243c6c2c0dc09c0140bc0b800804400008406002c01c01160b0d,
mkSt [w24,w2,w6,w0,w1,w3,w5,w4] 0x1cad9a4a118ad993cde53274c4613298943c1ea79382c0f0ea32b6580b054020b4b8506c308ce454b02c080068242044381c3c1009c13c00011408414013804400c00560a0a,
mkSt [w31,w2,w6,w0,w1,w3,w5,w4] 0x2eecbb5ad2aecb9ad1677358b49c76369ac160a6b32bd4caec6bb2d54094802020b4b0b850340c8870f8c85468e8086044241038003c1c09c1e00841d81c81e401c0101dc0ac07000560b8c,
mkSt [w2,w6,w0,w9,w1,w3,w5,w4] 0x1c592e8b4127392dd22952b346202c16b8900f782055ad0e135ec700a54acca025ac100b4b0547c6c0c6070bc4408783c20681c2c7400380dc09c0881241c815800018c26025c1d808401400c26402c01002000968a13,
mkSt [w12,w2,w6,w0,w1,w3,w5,w4] 0x1388b9d956587b824711705683f056256a3b9dc7b773b9a0ad4e22caa0a68024b4b0b85034740c78f038204454103c6860001c01009c41c1c82601e010c08412441808001c0300056098e,
mkSt [w16,w2,w6,w0,w1,w3,w5,w4] 0x2c59b6ad312909b64f6bd8d93e088a04d1220f781e56350c73d683b9a56348c02d6002420b4b0547c340c88f0bc7800602c24c03844683c081c0dc01009c1d802c1e000c2600440140844a84a40ac0a800968b10,
mkSt [w139,w2,w6,w0,w1,w3,w5,w4] 0xa526d8202023e79b50206719d021d5a6d8d0229cdda4991245444420c0bc54341c743c6000642c4424200c2a008802c27001c53451400408520789,
mkSt [w142,w2,w6,w0,w1,w3,w5,w4] 0xf2692b020100844c19c80854bd9c8086aaa4ac640431474a92b191222108820b86c445074095068382078e00c24101400c2a00881142700105440085380856080a,
mkSt [w2,w6,w0,w1,w3,w5,w15,w4] 0x2711793a6513193c12e2f094c0c1eed93aba020c76c9d5d4980289d124b18080c01cc854b80c4420503860783c2c0868108c005c011455056054c00c27002c0100c00096098b,
mkSt [w39,w2,w6,w0,w1,w3,w5,w4] 0xce5a352da6f2a2cc5d94b97ac1c34f47cba1ceca5b3a1d0956bb296c893801cb054bc340c8c20443cc0382c081c60786810005f803c01454c5f456001c2700580056098a,
mkSt [w11,w2,w6,w0,w1,w3,w5,w4] 0x2d05aad15690ea984a1d49582460350482219f06a22b41800b3c3a88ad06001820b4b0c0b8340c88547c09a4786880c844603c101c0067866456056808809c64801c0e42a000560b0b,
mkSt [w2,w6,w0,w1,w3,w5,w4,w211] 0x2826146b55aa659ebf51add18a8643057e805c31182bf5d80b50985aacd580806198b86c443c0c78d87439a420081c68501024002a01146786bc02c54c00000c6b80106b400856160a0d,
mkSt [w74,w2,w6,w0,w1,w3,w5,w4] 0x92364c994923688c25ec8508ba4ec153a284925632b40a0c1248d8ca210881cc0bc543474393c601c68003c2420442c0c5606f86646fc2a001c0042b809d60889,
mkSt [w26,w2,w6,w0,w1,w3,w5,w4] 0x2d89bada62913b4a4b0d63880470d63887399f8db54381c00d3e36d505040018e4b4b054b86c0c8880d53c2c6838001c4450203c08101146645d467856003c71800c09c0140100f42a000960b0e,
mkSt [w2,w6,w0,w25,w1,w3,w5,w4] 0x2a93a3d500893a464acf449542a0b45803b1c4eca63bdcae954a8682a907435c2068541c18140c74000844b88860b43c50b0386c2409c12477877404400008401075404808001d60a8c,
mkSt [w32,w2,w6,w0,w1,w3,w5,w4] 0x288ca9d18248ca8bc5d14877cc25f4f944ba1d01a0c29d327b6832880095ca8020b4b0b86d0088bc5400740c50c43844681c3c2409c7f80001140ac08407c7fc7f418c01d60a0b,
mkSt [w144,w2,w6,w0,w1,w3,w5,w4] 0xb0488b1a0ac449445a08f1743584873618602cb438a9526682b110063141844c0bc45b83835002474000c3dd020781008882a007c27015887c00001c08560908,
mkSt [w2,w6,w0,w1,w3,w5,w7,w4] 0x208f7029619098231992ec8720c1aec8330940c952c114eab4502dcb04650054f860c0b85488746cb05068443c2c382488054c27000056004432801d60808,
mkSt [w2,w0,w1,w3,w5,w7,w4] 0x2613018b595356162523601e1f19561c10131956140f8b054c0b83808443c2c3474000c780460106800088054c56027032958986,
mkSt [w19,w2,w0,w1,w3,w5,w4] 0x1f4b9f9a1f67a4e35d9a20df5d9a1815174d9b1513054c0bc381c443c74340c002c100860207868049b854c00056027021958986,
mkSt [w2,w6,w0,w1,w3,w5,w4,w106] 0xc9c9eb4d57e9cbc9cd426665e35460d8dfc54adcda585bcd4e5310c78b0c0bc540c34dc88381c68740080443c2024082c5609d49d804400001c2a158a87,
mkSt [w34,w2,w6,w0,w1,w3,w5,w4] 0x2ac65a29a66cc5904598a8435428b43a7d381cc551a2c1540a6b31508b0049c168b4b0c0b86c50881c547c0cbc68743844203c102400009c07c5608b0a2ca280442a001d60a8a,
mkSt [w2,w6,w71,w0,w1,w3,w5,w4] 0x170681b01c0e0794458c80794458c90103ba1ec1403b81a2c85b2900e80001c1511c68340c143820443c740878607c1c50002a0088270a5ca5836004408560908,
mkSt [w147,w2,w6,w0,w1,w3,w5,w4] 0x164e758202022a5591022a7d990211fa75b1022d596a558d2442084446c601c787c643cc084002050440c802a0088114270010a80080a7408520789,
mkSt [w2,w6,w0,w1,w3,w5,w13,w4] 0x12e869b22210787bbd24d184380c6d087a39dc076843d1c08760358d044600801cb054443c0c8874c0083860bc788068b82400a8456054c11469c27078c01160988,
mkSt [w55,w2,w6,w0,w1,w3,w5,w4] 0x1f27a7d119f2ba6b36574d04c46454986841df2ea33b40508664ae8ca094828034801c78b8bc54740cc03868443c200024acc54c04403c5606a02707581240ad6088a,
mkSt [w2,w6,w21,w0,w1,w3,w5,w4] 0x14aa7bba9ac937a85150e64045166e64014424a1788442210082b5ca8f058380b4b178bc54340c882c0844387460b87820683c101c2400b18afc5608c06a437c2a004560b88,
mkSt [w2,w6,w0,w1,w3,w5,w4,w214] 0x285379bc158a777bbde6ec504488ef0579389c51782bc9c0524135d8a62580803821786c443c0c8878748408c01c68807c502400b18560b24b20114a082a001160a08,
mkSt [w76,w2,w6,w0,w1,w3,w5,w4] 0x96566d894965698caccd1578c2c2cf530385b6c65aa812881059584a0900001ccbc3c340c381c44687408c0605078207ce800560b4cafc54c000b502a00440ac38c09d6098b,
mkSt [w30,w2,w6,w0,w1,w3,w5,w4] 0x2d89bada268d3b384313686904713686803d1fecb5b380bc0d5626d140930140c4b4b0540c6cb8882dcc78681c443c10dc240074c02003c114afc9c4b1808809c56018c6b01240108340802a160b0f,
mkSt [w70,w2,w6,w0,w1,w3,w5,w4] 0x1bcb07c18181a117d4c18f1fccc19c1b17d4c1934d4f018ac1c844424c06c506088c878743c640044101c0c8054c0880dc2a0bccbb408558807,
mkSt [w2,w6,w0,w42,w1,w3,w5,w4] 0x1f8f89779f4ef5b370eeadab5cdaa8a1a75ce2a4a2219f5cda98961405864e0d468c0bcd06c140c38204598d87408502c7810601c3c24002a0270be8be40843e958d86,
mkSt [w43,w2,w6,w0,w1,w3,w5,w4] 0x9879901414163a116c15b9f0cc15c1b9916c1540c014906d24a44424c0bc6c50381c78743c602c001020440c8009c088270c303f008558886,
mkSt [w2,w6,w0,w1,w3,w5,w4,w44] 0xef8b4d8d891999ad6b0fa99d5b1823a7a55b1822219f9d5b181614020b054c5686c0c80e4c8443c7408502c1078601c24680009c54cc342704003fd58b86,
mkSt [w10,w2,w6,w0,w1,w3,w5,w4] 0x2ec9ad86eae9a6e4db9922cecd87201edcdb99160c00814986cac4c2d18b4b054c4b96850e4887868741c2c60200010443c0c80c602a040c56027040958b86]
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
mkSt [w2,w6,w0,w1,w3,w5,w4] 0x182d31162e2d2a2821122426211624222221161e1c0b4b054c0b86c0c88447408bc203c2c50387810601c68240054854c08800158c04]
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

end PEqualNP.Outside.V_meta_113144__k11_aux

theorem PEqualNP.Outside.V_meta_113144__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366918744002355614228035097591808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366918744002355614228035097591808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_113144__k11_aux.upper, PEqualNP.Outside.V_meta_113144__k11_aux.lower⟩
