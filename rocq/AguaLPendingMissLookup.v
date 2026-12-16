(** A successful projection search can only use a nonzero table
    pointer. Unwrap each original procedure, retaining the array and
    index of the load. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLProtectedArray
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingPool AguaLPendingMissTables
  AguaCheckerSourceProgram AguaCheckerSourcePart015 AguaCheckerSourcePart051.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLProtectedArray
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingPool AguaLPendingMissTables.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingMissLookup.
Local Notation P := AguaCheckerSourceProgram.
Lemma table_code : lookup P "tbl_row_get" = Some AguaCheckerSourceFn1644.
Proof. reflexivity. Qed.
Lemma find_code : lookup P "find_table" = Some AguaCheckerSourceFn0511.
Proof. reflexivity. Qed.
Lemma proj_code : lookup P "find_proj" = Some AguaCheckerSourceFn0509.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram W U add sub run exec invoke X64Words.eqb ld64.
Lemma frame k f args m vs t :
  allowed f = true -> run P k f args m = Ok (vs,t) -> Frame m t.
Proof.
  intros Yes Run a Tab.
  exact (call_array_preserved _ _ _ k _ _ _ _ _ (closed _ Tab) Yes
    (from_run _ _ _ _ _ _ Run) a eq_refl).
Qed.
Local Ltac reduce H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind heap locals localsInit nth
       setHeap setLocs setLoc Nat.eqb hd tl negb] in H.
Local Ltac unwrap Call Code H Values :=
  let sig := fresh "flag" in let last := fresh "last" in
  destruct (@invoke_body _ _ _ _ _ _ _ _ Code (from_run _ _ _ _ _ _ Call))
      as (sig & last & H & Values & _).
Local Ltac call H R :=
  rewrite invoke_from_run in H; reduce H;
  match type of H with
  | context [run ?p ?k ?f ?args ?m] =>
    let vs := fresh "replies" in let t := fresh "after" in
    destruct (run p k f args m) as [[vs t]|err] eqn:R;
    reduce H; [|discriminate H]
  end.
Local Ltac returned H Values :=
  let Eq := fresh "Eq" in let Last := fresh "Last" in
  injection H as Eq Last; first [rewrite <- Eq in Values | rewrite Eq in Values]; cbn [retVal] in Values.

Lemma table k h m vs t :
  run P k "tbl_row_get" [h] m = Ok (vs,t) ->
  hd (W 0) vs <> W 0 -> Row m (sub (hd (W 0) vs) (W 1)).
Proof.
  intros Run Live. unwrap Run table_code H Values.
  destruct k as [|j]; [rewrite exec_zero in H;discriminate|].
  rewrite exec_unroll in H. cbn [body AguaCheckerSourceFn1644] in H. reduce H. call H Ix.
  pose proof (frame _ "tbl_ix" _ _ _ _ eq_refl Ix) as Keep.
  repeat match type of H with
  | context [if X64Words.eqb ?x ?y then _ else _] =>
      destruct (X64Words.eqb x y);reduce H
  end; try discriminate H.
  all: match type of H with
  | context [ld64 ?m' ?a ?i] =>
      destruct (ld64 m' a i) as [v|err] eqn:Read;reduce H;[|discriminate H];
      returned H Values;subst vs;
      apply (transfer _ _ _ Keep);
      exists a,i,v;split;[cbn [arr tierA tables In];auto|exact (conj Read (conj Live eq_refl))]
  end.
Qed.
Lemma find k a b m vs t :
  run P k "find_table" [a;b] m = Ok (vs,t) ->
  hd (W 0) vs <> W 0 -> Row m (sub (hd (W 0) vs) (W 1)).
Proof.
  intros Run Live. unwrap Run find_code H Values.
  destruct k as [|j];[rewrite exec_zero in H;discriminate|].
  rewrite exec_unroll in H. cbn [body AguaCheckerSourceFn0511] in H. reduce H. call H Env.
  match type of H with context [X64Words.eqb ?x ?y] =>
    destruct (X64Words.eqb x y); reduce H end.
  { returned H Values. subst vs. contradiction (Live eq_refl). }
  match type of H with context [Z.ltb ?x ?y] => destruct (Z.ltb x y);reduce H end.
  2: { returned H Values. subst vs. contradiction (Live eq_refl). }
  call H Lookup. returned H Values. subst vs.
  exact (transfer _ _ _ (frame _ "env_row_get" _ _ _ _ eq_refl Env) (table _ _ _ _ _ Lookup Live)).
Qed.
Theorem found k a b c m vs t :
  run P k "find_proj" [a;b;c] m = Ok (vs,t) ->
  hd (W 0) vs <> W 0 -> Row m (hd (W 0) (tl vs)).
Proof.
  intros Run Live. unwrap Run proj_code H Values.
  destruct k as [|j];[rewrite exec_zero in H;discriminate|].
  rewrite exec_unroll in H. cbn [body AguaCheckerSourceFn0509] in H. reduce H.
  destruct (U (W 4294967295) <? U b);reduce H;[discriminate|].
  call H Find.
  match type of H with context [X64Words.eqb ?x ?y] =>
    destruct (X64Words.eqb x y) eqn:Zero; reduce H end.
  { returned H Values. subst vs. contradiction (Live eq_refl). }
  apply X64Words.eqb_false in Zero.
  match type of H with context [ld64 ?m' ?a ?i] =>
    destruct (ld64 m' a i) as [v|err] eqn:Read;reduce H;[|discriminate H] end.
  destruct (U c <? U v);reduce H;returned H Values;subst vs.
  - exact (find _ _ _ _ _ _ Find Zero).
  - contradiction (Live eq_refl).
Qed.
End AguaLPendingMissLookup.
