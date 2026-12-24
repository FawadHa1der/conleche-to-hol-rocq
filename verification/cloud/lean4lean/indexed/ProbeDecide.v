(** A decision procedure for each budget. Only budget one needs
    information about arities of names outside the two inputs. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel EnvDeclTheory.
From Joint Require Import StratClosed Spectrum Escape LimitDecl MultiDecl FlexDecl
  SharedDecl SharedSearch SharedSpectrum SharedContext SharedCompare
  CutViewContext CutViewSharp ProbeOne ProbeUnary.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition match_prefix J K rs ss :=
  forallb (fun k => Bool.eqb (reaches J K rs k) (reaches J K ss k))
    (seq 0 (S (S (Nat.max (limit rs) (limit ss))))).

Definition decide J K rs ss wide k :=
  match k with
  | 0 => Bool.eqb (totalb J K rs) (totalb J K ss)
  | 1 => Bool.eqb (escapeb J K rs) (escapeb J K ss) &&
         match_prefix J K rs ss &&
         (negb (wide || escapeb J K rs) || compareb J K rs ss)
  | _ => compareb J K rs ss
  end.

Section Exact.
Context {J:ranks} {K:width} {rs ss:list entry} (r:valid J K rs) (s:valid J K ss).

Lemma hit k : reaches J K rs k = true <-> initial J rs k.
Proof.
  unfold reaches,initial. rewrite forallb_forall. split.
  - intros h b m. destruct (Nat.le_gt_cases b (limit rs)).
    + apply (cross_spec r),h,in_seq. lia.
    + apply persistent; [lia|]. apply (cross_spec r),h,in_seq. lia.
  - intros h b m. apply in_seq in m. apply (cross_spec r),h. lia.
Qed.
End Exact.

Section Decide.
Context {J:ranks} {K:width} {rs ss:list entry} (r:valid J K rs) (s:valid J K ss).

Lemma all_prefix : match_prefix J K rs ss = true <->
  forall k, initial J rs k <-> initial J ss k.
Proof.
  unfold match_prefix. rewrite forallb_forall. split.
  - intros h k. set (j := Nat.min k (S (Nat.max (limit rs) (limit ss)))).
    specialize (h j ltac:(apply in_seq;unfold j;lia)).
    rewrite bit in h. rewrite <- (hit r),<- (hit s).
    unfold reaches in *. unfold j in h.
    replace (Nat.min k (S (limit rs))) with
      (Nat.min (Nat.min k (S (Nat.max (limit rs) (limit ss)))) (S (limit rs))) by lia.
    replace (Nat.min k (S (limit ss))) with
      (Nat.min (Nat.min k (S (Nat.max (limit rs) (limit ss)))) (S (limit ss))) by lia.
    exact h.
  - intros h k _. rewrite bit,(hit r),(hit s). apply h.
Qed.

Lemma empty_case L : keeps J L rs -> valid L K ([] ++ rs) ->
  (test (world L K ([] ++ rs)) <-> totalb J K rs = true).
Proof.
  intros keep ok. unfold test. rewrite (bottom_sort_test (VEnvDeclsWF_to_VEnvWF (trace ok))),
    (total ok),<- (collapse_exact r),(total r).
  unfold escapes,crosses. rewrite (added [] _ keep).
  split;intros [h e];split.
  - intro b. specialize (h b). rewrite (added [] _ keep) in h.
    destruct h as [[? [? [? [[] _]]]]|yes];assumption.
  - destruct e as [[? [? [? [[] _]]]]|yes];assumption.
  - intro b. rewrite (added [] _ keep). now right.
  - now right.
Qed.
End Decide.

Theorem correct J K rs ss wide k : valid J K rs -> valid J K ss ->
  (k = 1 -> (wide = true <-> spare K rs ss)) ->
  (decide J K rs ss wide k = true <-> stable J K rs ss k).
Proof.
  intros r s w. destruct k as [|[|k]];cbn [decide].
  - rewrite bit. split.
    + intros h L ts len a b l t. destruct ts;[|cbn in len;lia].
      now rewrite (empty_case r a l),(empty_case s b t).
    + intro h. assert (a : keeps J J rs) by (intros n v m;reflexivity).
      assert (b : keeps J J ss) by (intros n v m;reflexivity).
      rewrite <- (@empty_case J K rs r J a r),<- (@empty_case J K ss s J b s).
      exact (h J [] (le_n _) a b r s).
  - rewrite (characterization r s),!andb_true_iff,bit,(all_prefix r s).
    rewrite orb_true_iff,negb_true_iff,<- (compare_exact r s),(context_exact r s).
    unfold observations. specialize (w eq_refl).
    rewrite <- w,<- (escape_spec r),<- (escape_spec s).
    destruct wide,(escapeb J K rs),(escapeb J K ss);cbn;intuition discriminate.
  - rewrite <- (compare_exact r s),(context_exact r s).
    split;[apply stable_all|]. intro h. apply (two_exact r s).
    intros L ts len. apply h. lia.
Qed.

Corollary unary J rs ss k : valid J one rs -> valid J one ss ->
  (decide J one rs ss false k = true <-> stable J one rs ss k).
Proof.
  intros r s. apply (@correct J one rs ss false k r s). intros _. split;[discriminate|].
  intros [n [_ [_ bad]]]. unfold one in bad. lia.
Qed.

Print Assumptions hit.
Print Assumptions all_prefix.
Print Assumptions empty_case.
Print Assumptions correct.
Print Assumptions unary.
