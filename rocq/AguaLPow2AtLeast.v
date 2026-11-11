(** The exact fixed-width bit-smearing function used by presize_tables.
    This theorem identifies its returned word and proves it changes no heap. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPow2AtLeast.
Definition smear x shift := evalBin BOr x (evalBin BShr x (W shift)).
Definition pow2Smeared n := fold_left smear [1;2;4;8;16;32] (evalBin BSub n (W 1)).
Definition pow2Result n := evalBin BAdd (pow2Smeared n) (W 1).
Definition smearStatement shift := Assign 1 (Binary BOr (Var 1) (Binary BShr (Var 1) (Const (W shift)))).
Definition pow2Body := Seq (Assign 1 (Binary BSub (Var 0) (Const (W 1))))
  (fold_right (fun shift tail=>Seq (smearStatement shift) tail)
    (Return [Binary BAdd (Var 1) (Const (W 1))]) [1;2;4;8;16;32]).
Definition pow2Function := FunDecl 1 2 pow2Body.
Local Opaque W U evalBin.
Theorem pow2_body_success p k s r t : step p k pow2Body s=Ok (r,t) ->
  r=Returned [pow2Result (locals s 0%nat)] /\ heap t=heap s.
Proof.
  cbn [pow2Body fold_right smearStatement step evalE evalArgs bind setLoc locals].
  intro H; inversion H; split; [|reflexivity].
  unfold pow2Result,pow2Smeared; cbn [fold_left smear]; reflexivity.
Qed.
Theorem pow2_invoke_success p fuel name n s values t :
  lookup p name=Some pow2Function -> invoke p (exec p fuel) name [n] s=Ok (values,t) ->
  values=[pow2Result n] /\ t=s.
Proof.
  intros Lookup Run; destruct (@invoke_body p (exec p fuel) name pow2Function [n] s values t Lookup Run)
    as [r [u [Body [Values State]]]].
  destruct fuel as [|fuel]; [discriminate|].
  destruct (@pow2_body_success p (exec p fuel) (AguaL.State (heap s) (localsInit [n])) r u Body)
    as [R Heap]; subst r; cbn [retVal locals localsInit nth heap] in *.
  split; [exact Values|rewrite State,Heap; destruct s; reflexivity].
Qed.
Print Assumptions pow2_invoke_success.
End AguaLPow2AtLeast.
