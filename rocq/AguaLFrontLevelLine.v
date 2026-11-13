(** Exact source line and constructor selected by the four machine-word tags
    used in the actual frontend level-line dispatcher. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Frontend Syntax X64Words AguaLFrontNatIds.
Import ListNotations X64Words AguaLFrontNatIds.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLevelLine.
Definition frontLevelRead names levels kind a b : option Syntax.Level :=
  if eqb kind (W 1) then option_map Syntax.LSucc (table_get levels (wordId a)) else
  if eqb kind (W 2) then
    match table_get levels (wordId a),table_get levels (wordId b) with
    | Some u,Some v=>Some(Syntax.LMax u v)|_,_=>None end else
  if eqb kind (W 3) then
    match table_get levels (wordId a),table_get levels (wordId b) with
    | Some u,Some v=>Some(Syntax.LIMax u v)|_,_=>None end else
  if eqb kind (W 4) then option_map Syntax.LParam (table_get names (wordId a)) else None.
Definition frontLevelLine i kind a b : option LineRec :=
  if eqb kind (W 1) then Some(LRLevelSucc (wordId i) (wordId a)) else
  if eqb kind (W 2) then Some(LRLevelMax (wordId i) (wordId a) (wordId b)) else
  if eqb kind (W 3) then Some(LRLevelIMax (wordId i) (wordId a) (wordId b)) else
  if eqb kind (W 4) then Some(LRLevelParam (wordId i) (wordId a)) else None.
Theorem front_level_apply st i kind a b value :
  table_bound (st_levels st) (wordId i)=false ->
  frontLevelRead (st_names st) (st_levels st) kind a b=Some value ->
  exists line,frontLevelLine i kind a b=Some line /\
    applyLine st line=inr(mkStateD (st_names st) ((wordId i,value)::st_levels st) (st_exprs st) (st_decls st)).
Proof.
  intros Fresh Read;unfold frontLevelRead in Read;unfold frontLevelLine.
  destruct (eqb kind (W 1)) eqn:One.
  - destruct (table_get (st_levels st) (wordId a)) as [u|] eqn:A;cbn [option_map] in Read;[|discriminate].
    injection Read as Value;subst value;eexists;split;[reflexivity|cbn [applyLine];rewrite Fresh,A;reflexivity].
  - destruct (eqb kind (W 2)) eqn:Two.
    + destruct (table_get (st_levels st) (wordId a)) as [u|] eqn:A;
        destruct (table_get (st_levels st) (wordId b)) as [v|] eqn:B;try discriminate.
      injection Read as Value;subst value;eexists;split;[reflexivity|cbn [applyLine];rewrite Fresh,A,B;reflexivity].
    + destruct (eqb kind (W 3)) eqn:Three.
      * destruct (table_get (st_levels st) (wordId a)) as [u|] eqn:A;
          destruct (table_get (st_levels st) (wordId b)) as [v|] eqn:B;try discriminate.
        injection Read as Value;subst value;eexists;split;[reflexivity|cbn [applyLine];rewrite Fresh,A,B;reflexivity].
      * destruct (eqb kind (W 4)) eqn:Four;[|discriminate].
        destruct (table_get (st_names st) (wordId a)) as [n|] eqn:A;cbn [option_map] in Read;[|discriminate].
        injection Read as Value;subst value;eexists;split;[reflexivity|cbn [applyLine];rewrite Fresh,A;reflexivity].
Qed.
Print Assumptions front_level_apply.
End AguaLFrontLevelLine.
