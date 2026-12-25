(** The exterior supports are the old ordinary masks plus one
    family with all markers active and a spare outside coordinate.
    Only ordinary masks with a spare coordinate pay a second price. *)
From Stdlib Require Import List Arith Lia Bool.
From Joint Require Import SparseGate SparseQueries SupportWeight WinnerFocus WinnerCount
  WindowCount WindowExact.
From Joint Require WindowExactCount PeakCount.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition interior k :=
  remove (list_eq_dec Bool.bool_dec) (repeat true k) (omit_word false k).
Definition extra h k := join (words 1) (join (interior k) [repeat true h]).
Definition masks h k := WindowExactCount.eligible h k ++ extra h k.
Definition different (w v:word) := if list_eq_dec Bool.bool_dec w v then false else true.
Definition mixed h k (w:word) :=
  different (firstn k (List.tl w)) (repeat true k) &&
  different (skipn (S k) w) (repeat true h).
Definition fee h k w := weight w + (if mixed h k w then 1 else 0).
Fixpoint sum h k ws :=
  match ws with []=>0 | w::rest=>fee h k w + sum h k rest end.
Definition total h k := h*2^(h-1)+3+sum h k (masks h k).

Lemma mix h k w : mixed h k w=true <->
  firstn k (List.tl w)<>repeat true k /\ skipn (S k) w<>repeat true h.
Proof.
  unfold mixed,different. rewrite andb_true_iff.
  destruct (list_eq_dec _ _ _),(list_eq_dec _ _ _);intuition congruence.
Qed.

Lemma middle k w : In w (interior k) <->
  length w=k /\ w<>repeat false k /\ w<>repeat true k.
Proof.
  unfold interior. split.
  - intro hit. apply in_remove in hit as [hit absent]. rewrite retained in hit. tauto.
  - intros [len [live spare]]. apply in_in_remove;[assumption|now apply retained].
Qed.

Lemma more h k w : In w (extra h k) <->
  length w=width h k /\ PeakCount.live h k w /\
  skipn (S k) w=repeat true h /\ firstn k (List.tl w)<>repeat true k.
Proof.
  unfold extra,width,PeakCount.live. rewrite joined. split.
  - intros (s & r & one & blocks & ->).
    apply lengths in one. destruct s as [|b [|c s]];try discriminate.
    apply joined in blocks as (v & u & mv & [<-|[]] & ->).
    apply middle in mv as (lv & live & spare).
    cbn [app length skipn List.tl]. rewrite length_app,repeat_length,(@split_first v _ k lv).
    rewrite skipn_app,lv,Nat.sub_diag,skipn_all2 by lia.
    cbn [app skipn]. repeat split;auto;lia.
  - destruct w as [|b w];[intros [bad _];discriminate|]. cbn [length skipn List.tl].
    intros (size & live & full & spare). exists [b],w. split;[now apply lengths|].
    split;[|reflexivity]. apply joined. exists (firstn k w),(skipn k w).
    rewrite middle,length_firstn,firstn_skipn. cbn [In]. repeat split;auto;lia.
Qed.

Theorem member h k w : In w (masks h k) <->
  length w=width h k /\ PeakCount.live h k w /\
  (skipn (S k) w<>repeat true h \/ firstn k (List.tl w)<>repeat true k).
Proof.
  unfold masks. rewrite in_app_iff,WindowExactCount.admissible,more.
  unfold window,PeakCount.live. destruct (list_eq_dec Bool.bool_dec (skipn (S k) w) (repeat true h));tauto.
Qed.

Lemma unique h k : NoDup (masks h k).
Proof.
  unfold masks. apply NoDup_app;[apply WindowExactCount.unique_supports| |].
  - apply (@join_unique _ _ 1);[apply SparseQueries.distinct| |intros;now apply lengths].
    apply (@join_unique _ _ k).
    + unfold interior. generalize (proj1 (erased false k)). generalize (omit_word false k).
      intros ws nd. induction nd as [|r rs non nd ih];[constructor|].
      cbn [remove]. destruct (list_eq_dec _ _ _);[assumption|].
      constructor;[intro hit;apply in_remove in hit;tauto|assumption].
    + constructor;[cbn;tauto|constructor].
    + intros v hit. now apply middle in hit as [-> _].
  - intros w a b. rewrite WindowExactCount.admissible in a. rewrite more in b.
    unfold window in a. tauto.
Qed.

(** Bit words are written most significant first. *)
Lemma block_positions (v u:word) :
  (v=repeat true (length v) -> forall j,j<length v -> In (length u+j) (positions (v++u))) /\
  (v<>repeat true (length v) -> exists j,j<length v /\ ~In (length u+j) (positions (v++u))).
Proof.
  induction v as [|[|] v [yes no]].
  - cbn;split;[lia|congruence].
  - cbn [app length repeat positions In]. rewrite length_app. split.
    + intros e j lt. injection e as e. destruct (Nat.eq_dec j (length v)) as [->|ne].
      * left;lia.
      * right. apply yes;auto;lia.
    + intro ne. destruct (no ltac:(congruence)) as [j [lt absent]].
      exists j. split;[lia|]. intros [bad|bad];[lia|contradiction].
  - split;[discriminate|]. intro. exists (length v). split;[cbn;lia|].
    cbn [app positions]. intro hit. apply WinnerFocus.size in hit. rewrite length_app in hit. lia.
Qed.

Lemma positions_cut h k w : length w=width h k ->
  (firstn k (List.tl w)=repeat true k -> forall j,j<k -> In (h+j) (positions w)) /\
  (firstn k (List.tl w)<>repeat true k -> exists j,j<k /\ ~In (h+j) (positions w)).
Proof.
  destruct w as [|b w];[discriminate|]. unfold width. cbn [length List.tl]. intro len.
  pose proof (block_positions (firstn k w) (skipn k w)) as [yes no].
  rewrite firstn_skipn,length_firstn,length_skipn in yes,no.
  replace (length w-k) with h in yes,no by lia.
  replace (Nat.min k (length w)) with k in yes,no by lia.
  split.
  - intros all j lt. specialize (yes all j lt). destruct b;cbn [positions In];auto.
  - intro ne. destruct (no ne) as [j [lt off]]. exists j. split;[assumption|].
    destruct b;cbn [positions In];intuition lia.
Qed.
Lemma full h k w j : length w=width h k -> j<k -> ~In (h+j) (positions w) ->
  firstn k (List.tl w)<>repeat true k.
Proof. intros len lt off eq. exact (off (proj1 (@positions_cut h k w len) eq j lt)). Qed.
Lemma spare h k w : length w=width h k -> firstn k (List.tl w)<>repeat true k ->
  exists j,j<k /\ ~In (h+j) (positions w).
Proof. intro len. exact (proj2 (@positions_cut h k w len)). Qed.

Print Assumptions mix.
Print Assumptions middle.
Print Assumptions more.
Print Assumptions member.
Print Assumptions unique.
Print Assumptions block_positions.
Print Assumptions positions_cut.
Print Assumptions full.
Print Assumptions spare.
