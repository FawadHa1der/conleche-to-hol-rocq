(** Retain at most one entry per low cut, one for the entire final
    segment and one for escape. The resulting list is a filter of the
    original declaration list, preserving order, names and arities. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel.
From Joint Require Import LimitDecl MultiDecl FlexDecl SharedDecl
  SharedLevel SharedSearch SharedSpectrum SharedTail SharedContext.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma larger J rs ss p : incl rs ss -> witness J rs p -> witness J ss p.
Proof.
  intros sub [n [v [xs [m h]]]]. exists n,v,xs. exact (conj (sub _ m) h).
Qed.

Lemma keep_one J rs p : {witness J rs p} + {~witness J rs p} ->
  exists ss, incl ss rs /\ length ss <= 1 /\ (witness J rs p -> witness J ss p).
Proof.
  intros [[n [v [xs [m h]]]]|no].
  - exists [(n,v)]. split; [intros u [<-|[]];exact m|].
    split; [reflexivity|]. intro. exists n,v,xs. split; [now left|exact h].
  - exists []. split; [intros u []|]. split; [cbn; lia|tauto].
Qed.

Definition chosen (ys:list entry) n := existsb (name_eqb n) (map fst ys).
Definition retain (ys rs:list entry) := filter (fun r => chosen ys (fst r)) rs.

Lemma keys ys rs : map fst (retain ys rs) = filter (chosen ys) (map fst rs).
Proof.
  unfold retain. induction rs as [|r rs ih]; cbn; [reflexivity|].
  destruct (chosen ys (fst r)); cbn; congruence.
Qed.

Lemma retained ys rs : incl ys rs -> incl ys (retain ys rs).
Proof.
  intros sub r m. apply filter_In. split; [exact (sub _ m)|]. unfold chosen.
  apply existsb_exists. exists (fst r). split; [now apply in_map|apply name_eqb_refl].
Qed.

Section Support.
Context {J:ranks} {K:width} {rs:list entry} (ok:valid J K rs).

Lemma trim ys : valid J K (retain ys rs) /\ length (retain ys rs) <= length ys.
Proof.
  destruct ok as [nd w].
  assert (less := incl_filter (fun r : entry => chosen ys (fst r)) rs).
  assert (names : NoDup (map fst rs)) by (rewrite !NoDup_cons_iff in nd; tauto).
  assert (uniq : NoDup (map fst (retain ys rs))) by (rewrite keys; now apply NoDup_filter).
  split.
  - split.
    + change (incl (retain ys rs) rs) in less.
      pose proof (incl_map fst less) as small. rewrite !NoDup_cons_iff in nd |- *.
      cbn [In] in nd |- *. unfold incl in small. firstorder.
    + intros n v m. apply w. exact (less _ m).
  - assert (inc : incl (map fst (retain ys rs)) (map fst ys)).
    { rewrite keys. intros n h.
    apply filter_In in h as [_ h]. apply existsb_exists in h.
    destruct h as [m [p q]]. now apply name_eqb_eq in q; subst n. }
    pose proof (NoDup_incl_length uniq inc) as bound. now rewrite !length_map in bound.
Qed.

Lemma low d : exists ss, incl ss rs /\ length ss <= d /\
  forall b, b < d -> crosses J rs b -> crosses J ss b.
Proof.
  induction d as [|d [ss [sub [len h]]]].
  - exists []. split; [intros r []|]. split; [reflexivity|lia].
  - assert (dec : {crosses J rs d} + {~crosses J rs d}).
    { destruct (crossb J K rs d) eqn:e; [left;now apply (cross_spec ok)|].
      right. intro t. apply (cross_spec ok) in t. congruence. }
    destruct (keep_one dec) as [ys [s [k f]]]. exists (ss ++ ys).
    split; [now apply incl_app|]. split; [rewrite length_app; lia|].
    intros b t u. destruct (Nat.eq_dec b d) as [->|ne].
    + exact (larger (incl_appr _ (incl_refl ys)) (f u)).
    + exact (larger (incl_appl _ (incl_refl ss)) (h b ltac:(lia) u)).
Qed.

Lemma high : exists ss, incl ss rs /\ length ss <= 1 /\
  forall b, limit rs <= b -> crosses J rs b -> crosses J ss b.
Proof.
  destruct (tail ok) as [no|[k [le [[n [v [xs [m h]]]] first]]]].
  - exists []. split; [intros r []|]. split; [cbn;lia|]. intros b p q. contradiction (no b p q).
  - exists [(n,v)]. split; [intros u [<-|[]];exact m|]. split; [reflexivity|].
    intros b p q. pose proof (first b p q) as t.
    exists n,v,(map (raise (b-k)) xs). split; [now left|].
    replace b with (k+(b-k)) at 1 by lia.
    apply leap_raise; [pose proof (limited m);lia|exact h].
Qed.

Theorem compress : exists ys,
  valid J K (retain ys rs) /\ length (retain ys rs) <= limit rs + 2 /\
  contextual J K (retain ys rs) rs.
Proof.
  assert (dec : {escapes J rs} + {~escapes J rs}).
  { destruct (escapeb J K rs) eqn:e; [left;now apply (escape_spec ok)|].
    right. intro t. apply (escape_spec ok) in t. congruence. }
  destruct (low (limit rs)) as [x [sx [lx f]]].
  destruct high as [y [sy [ly g]]].
  destruct (keep_one dec) as [z [sz [lz h]]].
  set (ys := x ++ y ++ z).
  assert (sub : incl ys rs) by (unfold ys; auto using incl_app).
  pose proof (retained sub) as inc.
  assert (small : incl (retain ys rs) rs) by apply incl_filter.
  exists ys. destruct (trim ys) as [w k]. split; [exact w|]. split.
  - unfold ys in *. rewrite !length_app in k. lia.
  - apply extend. split.
    + intro b. split; [apply larger; exact small|]. intro p.
      eapply larger; [exact inc|]. destruct (lt_dec b (limit rs)).
      * eapply larger; [apply incl_appl, incl_refl|now apply f].
      * eapply larger; [apply incl_appr,incl_appl,incl_refl|apply g;auto;lia].
    + split; [apply larger; exact small|]. intro p. eapply larger; [exact inc|].
      eapply larger; [apply incl_appr,incl_appr,incl_refl|now apply h].
Qed.
End Support.

Print Assumptions larger.
Print Assumptions keep_one.
Print Assumptions keys.
Print Assumptions retained.
Print Assumptions trim.
Print Assumptions low.
Print Assumptions high.
Print Assumptions compress.
