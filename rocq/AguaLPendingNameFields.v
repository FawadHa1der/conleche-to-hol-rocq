(** Recover a live environment row and its parameter vector from the
    generated lookup bodies. Each bank contains adjacent stamp/pointer
    pairs. In particular, a pointer word is never used as a stamp. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPromotionList
  AguaLEnvPromoteCv AguaLPendingNameFrame AguaCheckerSourceData AguaCheckerSourceProgram
  AguaCheckerSourcePart014 AguaCheckerSourcePart048.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPromotionList
  AguaLEnvPromoteCv AguaLPendingNameFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingNameFields.
Local Notation P := AguaCheckerSourceProgram.
Lemma ix_code : lookup P "env_ix" = Some AguaCheckerSourceFn0453.
Proof. reflexivity. Qed.
Lemma row_code : lookup P "env_row_get" = Some AguaCheckerSourceFn0457.
Proof. reflexivity. Qed.
Lemma find_code : lookup P "env_find" = Some AguaCheckerSourceFn0452.
Proof. reflexivity. Qed.
Lemma cv_code : lookup P "str_cv" = Some AguaCheckerSourceFn1546.
Proof. reflexivity. Qed.

Definition offset h := evalBin BShl (evalBin BAnd h (W 1140850687)) (W 1).
Definition Row m p := exists a h stamp,
  In a banks /\ ld64 m (tier0 a) (offset h) = Ok stamp /\ stamp <> W 0 /\
  ld64 m (tier0 a) (add (offset h) (W 1)) = Ok p.
Definition RowParameter m n := exists p base, Row m p /\
  ld64 m (tier0 136) (add p (W 2)) = Ok base /\
  ld64 m (tier0 136) (add p (W 3)) = Ok (W 1) /\
  ld64 m (tier0 136) base = Ok n.
Lemma bank a : In a banks -> In a arrays.
Proof. intro I. exact (or_intror (or_intror (or_intror I))). Qed.
Lemma row_transfer m t p : Frame m t -> Row t p -> Row m p.
Proof.
  intros Keep (a & h & stamp & A & S & Live & Ptr).
  rewrite (load _ _ a (offset h) Keep (bank _ A)) in S.
  rewrite (load _ _ a (add (offset h) (W 1)) Keep (bank _ A)) in Ptr.
  exists a,h,stamp. exact (conj A (conj S (conj Live Ptr))).
Qed.
Lemma parameter_transfer m t n : Frame m t -> RowParameter t n -> RowParameter m n.
Proof.
  intros Keep (p & base & R & B & C & Read).
  rewrite (load _ _ 136 (add p (W 2)) Keep (or_introl eq_refl)) in B.
  rewrite (load _ _ 136 (add p (W 3)) Keep (or_introl eq_refl)) in C.
  rewrite (load _ _ 136 base Keep (or_introl eq_refl)) in Read.
  exists p,base. exact (conj (row_transfer _ _ _ Keep R) (conj B (conj C Read))).
Qed.

Local Opaque AguaCheckerSourceProgram AguaCheckerSourceData0000 W U add sub run exec invoke
  X64Words.eqb ld64 ldc.
Local Ltac reduce H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind heap locals localsInit nth
       setHeap setLocs setLoc Nat.eqb hd tl negb] in H.
Local Ltac start k Run Code Decl H Values :=
  let sig := fresh "flag" in let last := fresh "last" in let j := fresh "fuel" in
  destruct (@invoke_body _ _ _ _ _ _ _ _ Code (from_run _ _ _ _ _ _ Run))
    as (sig & last & H & Values & _);
  destruct k as [|j];[rewrite exec_zero in H;discriminate|];
  rewrite exec_unroll in H;cbn [body Decl] in H;reduce H.
Local Ltac subcall H R :=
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
Lemma ix k h m vs t :
  run P k "env_ix" [h] m = Ok (vs,t) -> hd (W 0) (tl vs) = offset h.
Proof.
  intro Run. start k Run ix_code AguaCheckerSourceFn0453 H Values.
  match type of H with context [ldc ?d ?i] =>
    destruct (ldc d i) as [tag|err];reduce H;[|discriminate H] end.
  returned H Values. subst vs. reflexivity.
Qed.
Lemma row k h m vs t :
  run P k "env_row_get" [h] m = Ok (vs,t) ->
  hd (W 0) vs <> W 0 -> Row m (hd (W 0) (tl vs)).
Proof.
  intros Run Live. start k Run row_code AguaCheckerSourceFn0457 H Values. subcall H Index.
  pose proof (call _ "env_ix" _ _ _ _ eq_refl Index) as Keep.
  rewrite (ix _ _ _ _ _ Index) in H.
  repeat match type of H with
  | context [if X64Words.eqb ?x ?y then _ else _] =>
      destruct (X64Words.eqb x y);reduce H
  end;try discriminate H.
  all: match type of H with
  | context [ld64 ?m' (tier0 ?a) (offset ?key)] =>
      destruct (ld64 m' (tier0 a) (offset key)) as [stamp|err] eqn:S;reduce H;[|discriminate H];
      destruct (ld64 m' (tier0 a) (add (offset key) (W 1))) as [p|err] eqn:Ptr;
        reduce H;[|discriminate H];
      returned H Values;subst vs;apply (row_transfer _ _ _ Keep);
      exists a,key,stamp;split;[cbn [banks In];auto 8|exact (conj S (conj Live Ptr))]
  end.
Qed.
Lemma found k a b m vs t :
  run P k "env_find" [a;b] m = Ok (vs,t) ->
  hd (W 0) vs <> W 0 -> Row m (hd (W 0) (tl vs)).
Proof.
  intros Run Live. start k Run find_code AguaCheckerSourceFn0452 H Values. subcall H Env.
  match type of H with context [X64Words.eqb ?x ?y] =>
    destruct (X64Words.eqb x y) eqn:Zero;reduce H end.
  { returned H Values. subst vs. contradiction (Live eq_refl). }
  match type of H with context [Z.ltb ?x ?y] =>
    destruct (Z.ltb x y);reduce H end.
  - returned H Values. subst vs. exact (row _ _ _ _ _ Env (proj1 (X64Words.eqb_false _ _) Zero)).
  - returned H Values. subst vs. contradiction (Live eq_refl).
Qed.
Lemma header k p m vs t :
  run P k "str_cv" [p] m = Ok (vs,t) ->
  ld64 m (tier0 136) (add p (W 2)) = Ok (hd (W 0) vs) /\
  ld64 m (tier0 136) (add p (W 3)) = Ok (hd (W 0) (tl vs)).
Proof.
  intro Run. start k Run cv_code AguaCheckerSourceFn1546 H Values.
  destruct (ld64 m (tier0 136) (add p (W 2))) as [base|err] eqn:B;reduce H;[|discriminate H].
  destruct (ld64 m (tier0 136) (add p (W 3))) as [cnt|err] eqn:C;reduce H;[|discriminate H].
  destruct (ld64 m (tier0 136) (add p (W 4))) as [ty|err];reduce H;[|discriminate H].
  returned H Values. subst vs. split;reflexivity.
Qed.
End AguaLPendingNameFields.
