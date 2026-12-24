(** Positive certificates for numerical collapse, total collapse
    and selector equality. The checker only reads the supplied rows
    and evaluates the two levels. It never enumerates masks or grids. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import Spectrum Numerical Unbounded MultiDecl FlexDecl
  SharedDecl SharedLevel SharedSearch SharedSpectrum SharedTail AffineSearch.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition certificate := list token.
Fixpoint check J K rs (qs:list query) (ts:certificate) :=
  match qs,ts with
  | [],[] => true
  | q::more,t::rest => verify J K rs q t && check J K rs more rest
  | _,_ => false
  end.

Fixpoint generate J K rs (qs:list query) : option certificate :=
  match qs with
  | [] => Some []
  | q::more =>
      match search J K rs q with
      | None => None
      | Some t => option_map (cons t) (generate J K rs more)
      end
  end.

Definition cuts k := map (@Some nat) (seq 0 k).
Definition numbers rs := cuts (S (limit rs)).
Definition total rs := None :: numbers rs.
Definition plan rs v :=
  match ceiling v with
  | Some k => cuts (Nat.min k (S (limit rs)))
  | None => total rs
  end.

Theorem generated J K rs qs ts :
  generate J K rs qs = Some ts -> check J K rs qs ts = true.
Proof.
  revert ts. induction qs as [|q qs ih]; intros ts g; cbn [generate] in g.
  - injection g as <-. reflexivity.
  - destruct (search J K rs q) as [t|] eqn:s; [|discriminate].
    destruct (generate J K rs qs) as [rest|] eqn:r; [|discriminate].
    injection g as <-. cbn [check]. now rewrite (search_verified s),(ih rest eq_refl).
Qed.

Lemma length_checked J K rs qs ts :
  check J K rs qs ts = true -> length ts = length qs.
Proof.
  revert ts. induction qs;intros [|t ts] e; cbn in *;try discriminate;try reflexivity.
  apply andb_true_iff in e. f_equal. now apply IHqs.
Qed.

Lemma total_length J K rs ts :
  check J K rs (total rs) ts = true -> length ts = limit rs + 2.
Proof.
  intro ok. rewrite (length_checked ok).
  unfold total,numbers,cuts. cbn [length]. rewrite length_map,length_seq. lia.
Qed.

Lemma input_bound J rs n v : In (n,v) rs -> S (depth (J n)) <= boundary J rs.
Proof.
  intro m. unfold boundary. eapply Nat.le_trans; [|apply Nat.le_max_r].
  match goal with |- _ <= list_max ?ls =>
    pose proof (proj1 (list_max_le ls _) (le_n _)) as le end.
  rewrite Forall_forall in le. apply le,in_map_iff. exists (n,v). now split.
Qed.

Definition bounded (J:ranks) (K:width) (rs:list entry) (t:token) :=
  fst t < length rs /\
  length (snd t) <= list_max (map (fun nv => S (K (fst nv))) rs) /\
  Forall (fun x => x <= S (boundary J rs + limit rs)) (snd t).

Lemma token_bound J K rs q t : In q (total rs) ->
  verify J K rs q t = true -> bounded J K rs t.
Proof.
  destruct t as [i xs]. intros m h. apply verify_exact in h.
  destruct h as [n [v [e [[len small] _]]]]. pose proof (nth_error_In _ _ e) as row.
  unfold bounded. cbn [fst snd]. split.
  - apply nth_error_Some. congruence.
  - split.
    + rewrite len. match goal with |- _ <= list_max ?ls =>
        pose proof (proj1 (list_max_le ls _) (le_n _)) as le end.
      rewrite Forall_forall in le. apply le,in_map_iff. exists (n,v). now split.
    + rewrite Forall_forall in *. intros x a. specialize (small x a).
      destruct q as [b|].
      * destruct m as [bad|m]; [discriminate|]. apply in_map_iff in m.
        destruct m as [k [p mem]]. injection p as <-. apply in_seq in mem.
        cbn [cap] in small. lia.
      * pose proof (input_bound J row). pose proof (limited row).
        unfold cap,jump in small. lia.
Qed.

Theorem certificate_bound J K rs qs ts : incl qs (total rs) ->
  check J K rs qs ts = true -> Forall (bounded J K rs) ts.
Proof.
  revert ts. induction qs as [|q qs ih];intros [|t ts] inc h; try discriminate;[constructor|].
  cbn [check] in h. apply andb_true_iff in h as [u v]. constructor.
  - apply (token_bound (inc q (or_introl eq_refl)) u).
  - apply ih; [intros x m; apply inc; now right|exact v].
Qed.

Lemma cuts_original J K rs k :
  forallb (original J K rs) (cuts k) = forallb (crossb J K rs) (seq 0 k).
Proof.
  unfold cuts. induction (seq 0 k) as [|x xs ih]; [reflexivity|].
  cbn [map forallb]. now rewrite ih.
Qed.

Section Certify.
Context {J:ranks} {K:width} {rs:list entry} (ok:valid J K rs).

Lemma generator_original qs :
  yes (generate J K rs qs) = forallb (original J K rs) qs.
Proof.
  induction qs as [|q qs ih]; [reflexivity|].
  cbn [generate forallb]. rewrite <- ih, <- (answer_same ok q).
  unfold answer. destruct (search J K rs q), (generate J K rs qs); reflexivity.
Qed.

Theorem certificate_exact qs : yes (generate J K rs qs) = true <->
  exists ts, check J K rs qs ts = true.
Proof.
  split.
  - destruct (generate J K rs qs) eqn:g; [|discriminate]. intro. eexists. exact (generated g).
  - rewrite generator_original. intros [ts c]. revert ts c.
    induction qs as [|q qs ih]; intros [|t ts] c;try discriminate;try reflexivity.
    cbn [check] in c. apply andb_true_iff in c as [u v].
    cbn [forallb]. rewrite <- (answer_same ok q),(ih ts v),andb_true_r.
    apply (answer_exact ok). exact (verified_witness u).
Qed.

Theorem numbers_exact :
  numerical (world J K rs) <-> exists ts, check J K rs (numbers rs) ts = true.
Proof.
  rewrite <- certificate_exact,generator_original. unfold numbers.
  rewrite cuts_original. exact (numerical_iff ok).
Qed.

Theorem total_exact :
  collapsed (world J K rs) <-> exists ts, check J K rs (total rs) ts = true.
Proof.
  rewrite <- certificate_exact,generator_original,(collapse_exact ok).
  unfold total,numbers,totalb,allb. cbn [forallb]. rewrite cuts_original,andb_comm. reflexivity.
Qed.

Theorem selector_exact W v : vlevel_wf W v ->
  (equal_selectors (world J K rs) W v <-> exists ts, check J K rs (plan rs v) ts = true).
Proof.
  intro w. rewrite <- certificate_exact,generator_original,(exact_test ok w).
  unfold plan,passes. destruct (ceiling v).
  - rewrite cuts_original. reflexivity.
  - unfold total,numbers,totalb,allb. cbn [forallb]. rewrite cuts_original,andb_comm. reflexivity.
Qed.
End Certify.

Print Assumptions generated.
Print Assumptions length_checked.
Print Assumptions total_length.
Print Assumptions input_bound.
Print Assumptions token_bound.
Print Assumptions certificate_bound.
Print Assumptions cuts_original.
Print Assumptions generator_original.
Print Assumptions certificate_exact.
Print Assumptions numbers_exact.
Print Assumptions total_exact.
Print Assumptions selector_exact.
