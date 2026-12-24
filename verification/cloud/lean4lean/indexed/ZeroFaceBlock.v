(** One activation from rank zero versus transitive reachability. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum OriginAxis OriginCollapse.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import ZeroFace.

Definition fast (J:ranks) (K:width) (rs:list entry) :=
  existsb (fun p => free (S (K (fst p))) (J (fst p)) (snd p)) rs.

Fixpoint seed (J:ranks) (rs:list entry) :=
  match rs with
  | [] => 0
  | (n,v)::rest =>
    Nat.max (if val [] (J n) =? 0 then val [] v else 0) (seed J rest)
  end.

Lemma seed_spec (J:ranks) rs k : k <= seed J rs <->
  k = 0 \/ exists n v, In (n,v) rs /\ val [] (J n) = 0 /\ k <= val [] v.
Proof.
  induction rs as [|[n v] rs ih];cbn [seed In].
  - split;[intro;left;lia|intros [a|(i & w & bad & _)];contradiction || lia].
  - split.
    + intro h. destruct (Nat.le_gt_cases k (seed J rs)) as [small|large].
      * destruct (proj1 ih small) as [z|(i & w & m & p)];[auto|].
        right. exists i,w. auto.
      * destruct (val [] (J n) =? 0) eqn:q;[|lia]. apply Nat.eqb_eq in q.
        right. exists n,v. repeat split;auto;lia.
    + intros [a|(i & w & [eq|m] & z & le)];[lia| |].
      * injection eq as <- <-. rewrite z. cbn [Nat.eqb]. lia.
      * apply Nat.le_trans with (seed J rs);[apply ih;right;now exists i,w|lia].
Qed.

Section Block.
Context {J:ranks} {K:width} {rs:list entry} (ok:valid J K rs).
Let E := world J K rs.

Theorem first k :
  (k = 0 \/ exists n v, In (n,v) rs /\ direct (J n) v k) <->
  k <= seed J rs \/ fast J K rs = true.
Proof.
  rewrite seed_spec. unfold fast. rewrite existsb_exists. split.
  - intros [z|(n & v & m & d)];[auto|].
    apply (@optimum (S (K n)) (J n) v (proj2 (proj2 ok n v m))) in d.
    destruct d as [a|f];[left;right;now exists n,v|right;now exists (n,v)].
  - intros [[z|(n & v & m & p)]|[[n v] [m f]]];[auto| |].
    + right. exists n,v. split;[assumption|now exists []].
    + right. exists n,v. split;[assumption|].
      exact (proj1 (unlimited (J n) (proj2 (proj2 ok n v m))) f k).
Qed.

Theorem shortcut : fast J K rs = true -> collapsed E.
Proof.
  unfold fast. rewrite existsb_exists. intros [[n v] [m f]].
  pose proof (VEnvDeclsWF_to_VEnvWF (trace ok)) as wf.
  destruct (@ZeroFace.symbolic (S (K n)) (J n) v (proj2 (proj2 ok n v m)) f)
    as [ps [z out]]. unfold restrict_to in z,out.
  assert (eq : equal_selectors E 1 (vlevel_inst (parameters (S (K n)) (J n)) (J n))).
  { unfold E. rewrite (selector_spectrum wf (vlevel_inst_wf_any (J n) ps)),z. exact (at_zero wf). }
  pose proof (proj1 (selector_spectrum wf (vlevel_inst_wf_any v ps)) (activate ok m ps eq)) as hit.
  now rewrite out in hit.
Qed.

Theorem trimmed k : at_number E k <->
  forall b, seed J rs <= b -> b < k -> crosses J rs b.
Proof.
  unfold E. rewrite (rank_exact ok). split;[auto|].
  intros tail b lt. destruct (Nat.le_gt_cases (seed J rs) b) as [hi|lo];[now apply tail|].
  destruct (proj1 (seed_spec J rs (S b)) lo) as [bad|(n & v & m & z & p)];[lia|].
  exists n,v,[]. split;[assumption|]. unfold leap. lia.
Qed.

Theorem reached : at_number E (seed J rs).
Proof. apply trimmed. intros b le lt. lia. Qed.
End Block.

Theorem single J K rs : valid J K rs -> fast J K rs = true ->
  exists n v, In (n,v) rs /\ valid J K [(n,v)] /\ collapsed (world J K [(n,v)]).
Proof.
  intros ok f. unfold fast in f. apply existsb_exists in f as [[n v] [mem y]].
  assert (small : valid J K [(n,v)]).
  { split.
    - refine (@restrict name [nameB;nameL;nameR] (map (@fst name VLevel) rs) n (proj1 ok) _).
      exact (in_map (@fst name VLevel) rs (n,v) mem).
    - intros i w [e|[]]. injection e as <- <-. exact (proj2 ok _ _ mem). }
  exists n,v. split;[assumption|]. split;[assumption|].
  apply (shortcut small). unfold fast. apply existsb_exists. exists (n,v). now split;[left|].
Qed.

Print Assumptions seed_spec.
Print Assumptions first.
Print Assumptions shortcut.
Print Assumptions trimmed.
Print Assumptions reached.
Print Assumptions single.
