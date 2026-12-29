inductive proposition where
| atom (id : String)
| implies (p q : proposition)
| false

open proposition

def not (p : proposition) : proposition :=
  p.implies false

def true : proposition :=
  false.implies false

def ex_P :=
  /- P -> P -/
  (atom "P").implies (atom "P")

def ex_PQ :=
  /- P -> Q -> P -/
  (atom "P").implies ((atom "Q").implies (atom "P"))

def ex_PQR :=
  /- (P -> Q -> R) -> (P -> Q) -> P -> R -/
    ((atom "P").implies ((atom "Q").implies (atom "R"))).implies
    (((atom "P").implies (atom "Q")).implies ((atom "P").implies (atom "R")))


inductive provable : List proposition → proposition → Prop where
  | my_axiom : ∀ A p,
      p ∈ A →
      provable A p
  | implies_intro : ∀ A p q,
      provable (p :: A) q →
      provable A (implies p q)
  | implies_elim : ∀ A p q,
      provable A (implies p q) →
      provable A p →
      provable A q
  | false_elim : ∀ A p,
      provable A false →
      provable A p

theorem ex_P_provable : provable [] ex_P := by
  apply provable.implies_intro
  apply provable.my_axiom
  simp

theorem ex_PQ_provable : provable [] ex_PQ := by
  apply provable.implies_intro
  apply provable.implies_intro
  apply provable.my_axiom
  simp

theorem ex_mp : ∀ (P Q : String),
  provable [(atom P).implies (atom Q), (atom P)] (atom Q) := by
  intro P Q
  apply provable.implies_elim (p := atom P)
  · apply provable.my_axiom
    simp
  · apply provable.my_axiom
    simp


theorem ex_PQR_provable_lean : ∀ (P Q R : Prop),
  (P → Q → R) → (P → Q) → P → R := by
  intro P Q R h_PQR h_PQ h_P
  apply h_PQR
  · apply h_P
  · apply h_PQ
    apply h_P

theorem ex_PQR_provable_nd : provable [] ex_PQR := by
  apply provable.implies_intro
  apply provable.implies_intro
  apply provable.implies_intro
  apply provable.implies_elim (p := (atom "Q"))
  · apply provable.implies_elim (p := (atom "P"))
    · apply provable.my_axiom
      simp
    · apply provable.my_axiom
      simp
  · apply provable.implies_elim (p := (atom "P"))
    · apply provable.my_axiom
      simp
    · apply provable.my_axiom
      simp


theorem implies_trans : ∀ (P Q R : String),
  -- (P -> Q) -> ((Q -> R) -> (P -> R))
  provable []
    (((atom P).implies (atom Q)).implies
      (((atom Q).implies (atom R)).implies
        ((atom P).implies (atom R)))) := by
  intro P Q R
  apply provable.implies_intro
  apply provable.implies_intro
  apply provable.implies_intro
  apply provable.implies_elim (p := (atom Q))
  · apply provable.my_axiom
    simp
    done
  · apply provable.implies_elim (p := (atom P))
    apply provable.my_axiom
    simp
    apply provable.my_axiom
    simp
    done

theorem exfalso_quodlibet : ∀ (P : String),
  provable [] (implies false (atom P)) := by
  intro P
  apply provable.implies_intro
  apply provable.false_elim
  apply provable.my_axiom
  simp

theorem contrapositive_lean : ∀ (P Q : Prop),
  (P → Q) → ((¬ Q) → (¬ P)) := by
  intro P Q h_PQ
  unfold Not
  intro h_nQ h_P
  apply h_nQ
  apply h_PQ
  apply h_P

theorem contrapositive : ∀ (P Q : String),
  provable []
  (((atom P).implies (atom Q)).implies
    ((not (atom Q)).implies (not (atom P)))) := by
  intro P Q
  simp [_root_.not]
  apply provable.implies_intro
  apply provable.implies_intro
  apply provable.implies_intro
  apply provable.implies_elim (p := (atom Q))
  apply provable.my_axiom
  · simp
    done
  · apply provable.implies_elim (p := (atom P))
    apply provable.my_axiom
    · simp
      done
    · apply provable.my_axiom
      simp
      done


inductive type where
  | tvar (id : String)
  | arrow (t1 t2 : type)

open type

inductive expr where
  | var (id : String)
  | abs (id : String) (t : type) (e : expr)
  | app (e1 e2 : expr)

open expr

def e_I : expr :=
  -- fun (x:T) => x
  abs "x" (tvar "T") (var "x")

def e_K : expr :=
  -- fun (x:T) (y:U) => x
  abs "x" (tvar "T") (abs "y" (tvar "U") (var "x"))

def e_S : expr :=
  -- (* fun (x:T->U->V) (y:T->U) (z:T) => x z (y z) *)
  abs "x" ((tvar "T").arrow ( (tvar "U").arrow (tvar "V")))
    (abs "y" ((tvar "T").arrow (tvar "U"))
      (abs "z" (tvar "T")
        (((var "x").app (var "z")).app
            ((var "y").app (var "z")))))


abbrev tenv := List (String × type)

inductive hastype : tenv → expr → type → Prop where
  | t_var : ∀ E x t,
      (x, t) ∈ E →
      hastype E (var x) t
  | t_abs : ∀ E x t1 e t2,
      hastype ((x, t1) :: E) e t2 →
      hastype E (abs x t1 e) (t1.arrow t2)
  | t_app : ∀ E e1 t1 t2 e2,
      hastype E e1 (t1.arrow t2) →
      hastype E e2 t1 →
      hastype E (e1.app e2) t2


theorem e_I_typable :
  hastype [] e_I (arrow (tvar "T") (tvar "T")) := by
  unfold e_I
  apply hastype.t_abs
  apply hastype.t_var
  simp

theorem e_K_typable :
  hastype [] e_K ((tvar "T").arrow ((tvar "U").arrow (tvar "T"))) := by
  unfold e_K
  apply hastype.t_abs
  apply hastype.t_abs
  apply hastype.t_var
  simp

theorem e_S_typable :
  hastype [] e_S
    (((tvar "T").arrow ((tvar "U").arrow (tvar "V"))).arrow
        (((tvar "T").arrow (tvar "U")).arrow
          ((tvar "T").arrow (tvar "V")))) := by
  unfold e_S
  apply hastype.t_abs
  apply hastype.t_abs
  apply hastype.t_abs
  apply hastype.t_app (t1 := (tvar "U"))
  · apply hastype.t_app (t1 := (tvar "T"))
    · apply hastype.t_var
      simp
    · apply hastype.t_var
      simp
  · apply hastype.t_app (t1 := (tvar "T"))
    · apply hastype.t_var
      simp
    · apply hastype.t_var
      simp


def prog_B :=
  (abs "g" ((tvar "Y").arrow (tvar "Z"))
    (abs "f" ((tvar "X").arrow (tvar "Y"))
      (abs "x" (tvar "X")
        ((var "g").app ((var "f").app (var "x"))))))
-- fun (g:Y->Z) (f:X->Y) (x:X) => g (f x)

theorem prog_B_typable : ∃ (T : type),
  hastype [] prog_B T := by
  unfold prog_B
  -- forall X Y Z. (g:Y->Z) -> (f:X->Y) -> (x:X) -> Z
  exists ((tvar "Y").arrow (tvar "Z")).arrow
    (((tvar "X").arrow (tvar "Y")).arrow
      ((tvar "X").arrow (tvar "Z")))
  apply hastype.t_abs
  apply hastype.t_abs
  apply hastype.t_abs
  apply hastype.t_app (t1 := (tvar "Y"))
  · apply hastype.t_var
    simp
  · apply hastype.t_app (t1 := (tvar "X"))
    · apply hastype.t_var
      simp
    · apply hastype.t_var
      simp


def prog_C :=
  (abs "f" ((tvar "X").arrow ((tvar "Y").arrow (tvar "Z" )))
    (abs "y" (tvar "Y")
      (abs "x" (tvar "X")
        (((var "f").app (var "x")).app (var "y")))))
-- (fun (f:X->Y->Z) (y:Y) (x:X) => f x y) : (X->Y->Z) -> Y -> X -> Z

theorem prog_C_typable : ∃ (T : type),
  hastype [] prog_C T := by
  unfold prog_C
  exists ((tvar "X").arrow ((tvar "Y").arrow (tvar "Z"))).arrow
    ((tvar "Y").arrow ((tvar "X").arrow (tvar "Z")))
  apply hastype.t_abs
  apply hastype.t_abs
  apply hastype.t_abs
  apply hastype.t_app (t1 := (tvar "Y"))
  · apply hastype.t_app (t1 := (tvar "X"))
    · apply hastype.t_var
      simp
    · apply hastype.t_var
      simp
  · apply hastype.t_var
    simp


def prog_W_type :=
  ((tvar "X").arrow ((tvar "X").arrow (tvar "Y"))).arrow
    ((tvar "X").arrow (tvar "Y"))
-- : (X->X->Y) -> (X->Y)

theorem prog_W_typable : ∃ (e : expr),
  hastype [] e prog_W_type := by
  -- fun (f:X->X->Y) (x:X) => f x x
  unfold prog_W_type
  exists (abs "f" ((tvar "X").arrow ((tvar "X").arrow (tvar "Y")))
    (abs "x" (tvar "X") (((var "f").app (var "x")).app (var "x"))))
  apply hastype.t_abs
  apply hastype.t_abs
  apply hastype.t_app (t1 := (tvar "X"))
  · apply hastype.t_app (t1 := (tvar "X"))
    · apply hastype.t_var
      simp
    · apply hastype.t_var
      simp
  · apply hastype.t_var
    simp


def proposition_of_type (t : type) : proposition :=
  match t with
  | tvar x => atom x
  | arrow t1 t2 =>
    (proposition_of_type t1).implies (proposition_of_type t2)

def assumptions_of_tenv (E : tenv) : List proposition :=
  (E.map Prod.snd).map proposition_of_type

theorem aot_XY :
  assumptions_of_tenv
    [("x", tvar "X"), ("y", tvar "Y")]
  =
    [atom "X", atom "Y"] := by
  rfl


theorem in_snd : ∀ (X Y Z : Type) (x : X) (y : Y) (f : Y → Z) (l : List (X × Y)),
  (x, y) ∈ l → (f y) ∈ (l.map Prod.snd).map f := by
  intro X Y Z x y f l h_in
  cases l
  case nil =>
    simp at h_in
  case cons hd tl =>
    simp at h_in
    cases h_in
    case inl h =>
      rw [← h]
      simp
    case inr h =>
      simp
      right
      exists x, y


theorem curry_howard : ∀ E e t,
  hastype E e t →
  provable (assumptions_of_tenv E) (proposition_of_type t) := by
  intro E e t h_typing
  induction h_typing
  case t_var E x t h_in =>
    apply provable.my_axiom
    simp [assumptions_of_tenv]
    exists x, t
  case t_abs E x t1 e t2 h_typing ih =>
    apply provable.implies_intro
    apply ih
  case t_app E e1 t1 t2 e2 h_typing1 ih1 h_typing2 ih2 =>
    apply provable.implies_elim (p := proposition_of_type t1)
    · rw [proposition_of_type] at h_typing2
      exact h_typing2
    · exact ih2

namespace Propositional

inductive proposition where
  | atom (id : String)
  | implies (p q : proposition)
  | and (p q : proposition)
  | or (p q : proposition)
  | false

def not (f : proposition) : proposition :=
  .implies f .false

def true : proposition :=
  .implies .false .false

def iff (p q : proposition) :=
  (p.implies q).and (q.implies p)

inductive provable : List proposition → proposition → Prop where
  -- The first four rules were part of our previous development.
  | axiom : ∀ A p,
      p ∈ A →
      provable A p
  | implies_intro : ∀ A p q,
      provable (p :: A) q →
      provable A (p.implies q)
  | implies_elim : ∀ A p q,
      provable A (p.implies q) →
      provable A p →
      provable A q
  | false_elim : ∀ A p,
      provable A .false →
      provable A p
  -- The next six rules are new.
  | and_intro : ∀ A p q,
      provable A p →
      provable A q →
      provable A (p.and q)
  | and_elim_L : ∀ A p q,
      provable A (p.and q) →
      provable A p
  | and_elim_R : ∀ A (p q: proposition),
      provable A (p.and q) →
      provable A q
  | or_intro_L : ∀ A p q,
      provable A p →
      provable A (p.or q)
  | or_intro_R : ∀ A (p q: proposition),
      provable A q →
      provable A (p.or q)
  | or_elim : ∀ A p q r,
      provable (p :: A) r →
      provable (q :: A) r →
      provable A (p.or q) →
      provable A r

theorem p_np_implies_false : ∀ (p : Prop),
  p ∧ ¬ p → False := by
  intro p h
  rcases h with ⟨hp, hnp⟩
  apply hnp
  exact hp

theorem false_iff_inconsistency : ∀ (p : proposition),
  -- False ↔ p ∧ ¬ p
  provable [] (iff .false (p.and (not p))) := by
  intro p
  unfold iff
  apply provable.and_intro
  · apply provable.implies_intro
    apply provable.false_elim
    apply provable.axiom
    simp
  · apply provable.implies_intro
    apply provable.implies_elim (p := p)
    · apply provable.and_elim_R (p := p)
      unfold not
      apply provable.axiom
      simp
    · apply provable.and_elim_L (q := (not p))
      apply provable.axiom
      simp
      done

theorem and_comm : ∀ (p q : proposition),
  provable [] (iff (p.and q) (q.and p)) := by
  intro p q
  unfold iff
  apply provable.and_intro
  · apply provable.implies_intro
    apply provable.and_intro
    · apply provable.and_elim_R (p := p)
      apply provable.axiom
      simp
    · apply provable.and_elim_L (q := q)
      apply provable.axiom
      simp
  · apply provable.implies_intro
    apply provable.and_intro
    · apply provable.and_elim_R (p := q)
      apply provable.axiom
      simp
    · apply provable.and_elim_L (q := p)
      apply provable.axiom
      simp

theorem or_comm : ∀ (p q : proposition),
  provable [] (iff (p.or q) (q.or p)) := by
  intro p q
  unfold iff
  apply provable.and_intro
  · apply provable.implies_intro
    apply provable.or_elim (p := p) (q := q)
    · apply provable.or_intro_R (q := p)
      apply provable.axiom
      simp
    · apply provable.or_intro_L (p := q)
      apply provable.axiom
      simp
    · apply provable.axiom
      simp
  · apply provable.implies_intro
    apply provable.or_elim (p := q) (q := p)
    · apply provable.or_intro_R (q := q)
      apply provable.axiom
      simp
    · apply provable.or_intro_L (p := p)
      apply provable.axiom
      simp
    · apply provable.axiom
      simp

theorem and_distr_or : ∀ (p q r : proposition),
  provable [] (iff (p.and (q.or r)) ((p.and q).or (p.and r))) := by
  intro p q r
  unfold iff
  apply provable.and_intro
  · apply provable.implies_intro
    apply provable.or_elim (p := q) (q := r)
    · apply provable.or_intro_L
      apply provable.and_intro
      · apply provable.and_elim_L (q := (q.or r))
        apply provable.axiom
        simp
      · apply provable.axiom
        simp
    · apply provable.or_intro_R
      apply provable.and_intro
      · apply provable.and_elim_L (q := (q.or r))
        apply provable.axiom
        simp
      · apply provable.axiom
        simp
    · apply provable.and_elim_R (p := p)
      apply provable.axiom
      simp
  · apply provable.implies_intro
    apply provable.or_elim (p := (p.and q)) (q := (p.and r))
    · apply provable.and_intro
      · apply provable.and_elim_L (q := q)
        apply provable.axiom
        simp
      · apply provable.or_intro_L
        apply provable.and_elim_R (p := p)
        apply provable.axiom
        simp
    · apply provable.and_intro
      · apply provable.and_elim_L (q := r)
        apply provable.axiom
        simp
      · apply provable.or_intro_R
        apply provable.and_elim_R (p := p)
        apply provable.axiom
        simp
    · apply provable.axiom
      simp


theorem or_distr_and : ∀ (p q r : proposition),
  provable [] (iff (p.or (q.and r)) ((p.or q).and (p.or r))) := by
  intro p q r
  unfold iff
  apply provable.and_intro
  · apply provable.implies_intro
    apply provable.and_intro
    · apply provable.or_elim (p := p) (q := (q.and r))
      · apply provable.or_intro_L
        apply provable.axiom
        simp
      · apply provable.or_intro_R
        apply provable.and_elim_L (q := r)
        apply provable.axiom
        simp
      · apply provable.axiom
        simp
    · apply provable.or_elim (p := p) (q := (q.and r))
      · apply provable.or_intro_L
        apply provable.axiom
        simp
      · apply provable.or_intro_R
        apply provable.and_elim_R (p := q)
        apply provable.axiom
        simp
      · apply provable.axiom
        simp
  · apply provable.implies_intro
    apply provable.or_elim (p := p) (q := q)
    · apply provable.or_intro_L
      apply provable.axiom
      simp
    · apply provable.or_elim (p := p) (q := r)
      · apply provable.or_intro_L
        apply provable.axiom
        simp
      · apply provable.or_intro_R
        apply provable.and_intro
        · apply provable.axiom
          simp
        · apply provable.axiom
          simp
      · apply provable.and_elim_R (p := (p.or q))
        apply provable.axiom
        simp
    · apply provable.and_elim_L (q := (p.or r))
      apply provable.axiom
      simp

inductive type where
  | tvar (id : String)
  | arrow (t1 t2 : type)
  | product (t1 t2 : type)
  | sum (t1 t2 : type)
  | empty

inductive expr where
  | var (id : String)
  | abs (id : String) (t : type) (e : expr)
  | app (e1 e2 : expr)
  | magic (t : type) (e : expr)
  | pair (e1 e2 : expr)
  | fst (e : expr)
  | snd (e : expr)
  | inl (e1 : expr)
  | inr (e2 : expr)
  | case (e : expr) (id1 : String) (t1 : type) (e1 : expr)
                    (id2 : String) (t2 : type) (e2 : expr)

abbrev tenv := List (String × type)

inductive hastype : tenv → expr → type → Prop where
  /- The first three rules were part of our previous development. -/
  | t_var : ∀ E x t,
      (x, t) ∈ E →
      hastype E (.var x) t
  | t_abs : ∀ E x t1 e t2,
      hastype ((x, t1) :: E) e t2 →
      hastype E (.abs x t1 e) (t1.arrow t2)
  | t_app : ∀ E e1 t1 t2 e2,
      hastype E e1 (t1.arrow t2) →
      hastype E e2 t1 →
      hastype E (e1.app e2) t2
  /- The next seven rules are new. -/
  | t_magic : ∀ E e t,
      hastype E e empty →
      hastype E (.magic t e) t
  | t_pair : ∀ E e1 e2 t1 t2,
      hastype E e1 t1 →
      hastype E e2 t2 →
      hastype E (e1.pair e2) (t1.product t2)
  | t_fst : ∀ E e t1 t2,
      hastype E e (t1.product t2) →
      hastype E e.fst t1
  | t_snd : ∀ E e t1 t2,
      hastype E e (.product t1 t2) →
      hastype E e.snd t2
  | t_inl : ∀ E e t1 t2,
      hastype E e t1 →
      hastype E e.inl (t1.sum t2)
  | t_inr : ∀ E e t1 t2,
      hastype E e t2 →
      hastype E e.inr (.sum t1 t2)
  | t_case : ∀ E e x1 t1 e1 x2 t2 e2 t,
      hastype E e (t1.sum t2) →
      hastype ((x1, t1) :: E) e1 t →
      hastype ((x2, t2) :: E) e2 t →
      hastype E (e.case x1 t1 e1 x2 t2 e2) t

theorem swap_product :
  ∀ (t1 t2 : type), ∃ (e : expr),
    hastype [] e ((t1.product t2).arrow (t2.product t1)) := by
  intro t1 t2
  exists
    (.abs "p" (t1.product t2) ((expr.var "p").snd.pair (expr.var "p").fst))
  apply hastype.t_abs
  apply hastype.t_pair
  · apply hastype.t_snd (t1 := t1)
    apply hastype.t_var
    simp
  · apply hastype.t_fst (t2 := t2)
    apply hastype.t_var
    simp

end Propositional
