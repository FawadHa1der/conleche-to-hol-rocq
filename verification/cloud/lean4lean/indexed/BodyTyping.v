(** Reading a graded derivation produces a typing derivation at the
    corresponding type. No assumption of injectivity, normalization
    or general checker soundness enters this construction. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping.
From Joint Require Import CallReader ReadSub ReadSubAlpha PrefixMatch
  PrefixMatchInst BodyCalc.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma deepen ps e : forall d k x, d <= k -> read ps d e = Some x ->
  read ps k e = Some x.
Proof.
  induction e; intros d k x le h; cbn [read] in *; try discriminate; try exact h.
  { destruct (Nat.ltb_spec n d); [|discriminate].
    now rewrite (proj2 (Nat.ltb_lt n k) ltac:(lia)). }
  { destruct (read ps d e1) as [a|] eqn:p, (read ps d e2) as [b|] eqn:q;
      try discriminate. now rewrite (IHe1 d k _ le p), (IHe2 d k _ le q). }
  all: destruct (read ps d e1) as [a|] eqn:p, (read ps (S d) e2) as [z|] eqn:q;
    try discriminate;
    now rewrite (IHe1 d k _ le p), (IHe2 _ _ _ (le_n_S _ _ le) q).
Qed.

Lemma read_lookup ps bs : forall G i b, context ps bs = Some G ->
  nth_error bs i = Some b ->
  exists A d, read ps d (binding_type b) = Some A /\ length bs = S i + d /\
    VLookup G i (vliftN (S i) 0 A).
Proof.
  induction bs as [|[t [v|]] bs ih]; intros G i b g h;
    [destruct i;discriminate|discriminate|].
  cbn [context] in g. destruct (read ps (length bs) t) as [T|] eqn:r; [|discriminate].
  destruct (context ps bs) as [H|]; [|discriminate]. injection g as <-.
  destruct i.
  - injection h as <-. exists T, (length bs). split; [exact r|].
    split; [reflexivity|apply VLookupZero].
  - destruct (ih _ i _ eq_refl h) as [A [d [p [l v]]]].
    exists A,d. split; [exact p|]. split; [cbn;lia|].
    pose proof (VLookupSucc T v) as w. unfold vlift in w.
    rewrite vliftN_vliftN in w by lia. exact w.
Qed.

Section Derivation.
Context {ds:environment} {E:VEnv} {ps:list name} {cmp:expr -> expr -> bool}
  (rel:corresponds ds E)
  (compares:forall d e x T, read ps d e = Some T -> cmp e x = true ->
      read ps d x = Some T).

Theorem typed e : forall bs G ty,
  context ps bs = Some G -> grade cmp ds ps bs e = Some ty ->
  exists x T, read ps (length bs) e = Some x /\ read ps (length bs) ty = Some T /\
    VHasType E (length ps) G x T.
Proof.
  induction e; intros bs G ty g h; cbn [grade] in h; try discriminate.
  - destruct (nth_error bs n) as [b|] eqn:f; [|discriminate]. injection h as <-.
    destruct (read_lookup g f) as [A [d [r [l v]]]].
    exists (VBVar n), (vliftN (S n) 0 A). split.
    + cbn [read]. now rewrite (proj2 (Nat.ltb_lt n (length bs)) ltac:(lia)).
    + split; [rewrite l;apply read_lift;exact r|apply VHasType_bvar;exact v].
  - destruct (check_level ps l) as [[]| |] eqn:check; try discriminate. injection h as <-.
    destruct (@check_level_sound_vlevel ps l check) as [u [r wf]].
    exists (VSort u),(VSort (VLSucc u)). cbn [read vlevel_of_level].
    rewrite r. repeat split. now apply VHasType_sort.
  - destruct (get_constant ds ps n l) as [d| |] eqn:f; try discriminate. injection h as <-.
    assert (ok : infer 1 ds ps empty_context (EConst n l) =
        Accept (instantiate_levels (decl_params d) l (decl_type d))).
    { apply infer_iff. split; [lia|now exists d]. }
    destruct (infer_constant rel ok) as [x [T [p [q t]]]].
    exists x,T. split; [exact p|]. split; [eapply deepen;[apply Nat.le_0_l|exact q]|apply t].
  - destruct (grade cmp ds ps bs e1) as [[| | | | | | |n bi A B| | | |]|] eqn:f;
      try discriminate.
    destruct (grade cmp ds ps bs e2) as [t|] eqn:x; [|discriminate].
    destruct (cmp A t) eqn:match_type; [|discriminate]. injection h as <-.
    destruct (IHe1 _ _ _ g f) as [F [U [p [q op]]]].
    destruct (IHe2 _ _ _ g x) as [X [T [r [s arg]]]].
    cbn [read] in q. destruct (read ps (length bs) A) as [D|] eqn:a; [|discriminate].
    destruct (read ps (S (length bs)) B) as [C|] eqn:b; [|discriminate].
    injection q as <-. rewrite (compares a match_type) in s. injection s as <-.
    exists (VApp F X),(vinst0 C X). split; [cbn [read]; now rewrite p,r|].
    split; [exact (read_instantiate b r)|exact (VHasType_app op arg)].
  - destruct (exposed ps (grade cmp ds ps bs e1)) as [u|] eqn:a;
      [|discriminate]. apply exposed_ok in a as [a _].
    destruct (grade cmp ds ps (Build_binding e1 None :: bs) e2)
      as [t|] eqn:b'; [|discriminate]. injection h as <-.
    destruct (IHe1 _ _ _ g a) as [A [U [p [q dom]]]].
    cbn [read] in q. destruct (vlevel_of_level ps u); [|discriminate]. injection q as <-.
    assert (gg : context ps (Build_binding e1 None :: bs) = Some (A::G))
      by (cbn [context]; now rewrite p,g).
    destruct (IHe2 _ _ _ gg b') as [x [T [r [s body]]]].
    exists (VLam A x),(VForallE A T). cbn [read length] in *.
    rewrite p,r,s. repeat split. exact (VHasType_lam dom body).
  - destruct (exposed ps (grade cmp ds ps bs e1)) as [u|] eqn:a;
      [|discriminate]. apply exposed_ok in a as [a _].
    destruct (exposed ps (grade cmp ds ps (Build_binding e1 None :: bs) e2))
      as [v|] eqn:b'; [|discriminate]. apply exposed_ok in b' as [b' _].
    injection h as <-. destruct (IHe1 _ _ _ g a) as [A [U [p [q dom]]]].
    cbn [read] in q. destruct (vlevel_of_level ps u) as [i|] eqn:l; [|discriminate].
    injection q as <-.
    assert (gg : context ps (Build_binding e1 None :: bs) = Some (A::G))
      by (cbn [context]; now rewrite p,g).
    destruct (IHe2 _ _ _ gg b') as [B [V [r [s cod]]]].
    cbn [read] in s. destruct (vlevel_of_level ps v) as [j|] eqn:m; [|discriminate].
    injection s as <-.
    exists (VForallE A B),(VSort (VLIMax i j)). cbn [length] in r.
    cbn [read vlevel_of_level]. rewrite p,r,l,m. repeat split.
    exact (VHasType_forallE dom cod).
Qed.

End Derivation.

(** The bounded comparison suffices for both execution and typing. *)
Theorem infer_fast ds E ps e ty g G k :
  corresponds ds E -> context ps (bound_context g) = Some G ->
  grade core_alpha_eq ds ps (bound_context g) e = Some ty ->
  infer (S (S k)) ds ps g e = Accept ty /\
  exists x T, read ps (length (bound_context g)) e = Some x /\
    read ps (length (bound_context g)) ty = Some T /\ VHasType E (length ps) G x T.
Proof.
  intros rel ctx h. split; [exact (fast k h)|].
  exact (typed rel (@read_alpha ps) ctx h).
Qed.

(** With unbounded syntactic comparison we can instead certify the
    type of every successful run, including one past the alpha budget. *)
Theorem infer_checked ds E ps e ty g G fuel :
  corresponds ds E -> context ps (bound_context g) = Some G ->
  (exists z, grade expr_eqb ds ps (bound_context g) e = Some z) ->
  infer fuel ds ps g e = Accept ty ->
  exists x T, read ps (length (bound_context g)) e = Some x /\
    read ps (length (bound_context g)) ty = Some T /\ VHasType E (length ps) G x T.
Proof.
  intros rel ctx [z shape] ok. rewrite (agrees shape ok).
  exact (typed rel (@read_eqb ps) ctx shape).
Qed.

Print Assumptions deepen.
Print Assumptions read_lookup.
Print Assumptions typed.
Print Assumptions infer_fast.
Print Assumptions infer_checked.
