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
