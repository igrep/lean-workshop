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
