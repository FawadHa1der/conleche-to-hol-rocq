(** Complete actual limbs_eq function: both source slice guards are executed,
    all loads are checked, and successful output is the defined pool equality. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaFindRenaming AguaLArenaPool AguaLArenaPoolEquality
  AguaLArenaPoolResolve AguaLArenaStringReadCode AguaLArenaLimbsResolved AguaLArenaLimbsLoop.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaFindRenaming AguaLArenaPool AguaLArenaPoolEquality
  AguaLArenaPoolResolve AguaLArenaStringReadCode AguaLArenaLimbsResolved AguaLArenaLimbsLoop.
Unset Implicit Arguments.
Module AguaLArenaLimbsFunction.
Local Opaque U W.
Theorem limbs_function p fuel s r final : locals s 3=W 0 ->
  exec p fuel (body exactLimbsEq) s=Ok (r,final) -> heap final=heap s /\
  r=Returned [if poolEq (heap s) (locals s 0) (locals s 1) (locals s 2) (W 0) then W 1 else W 0].
Proof.
  intros Start; destruct fuel as [|fuel]; [discriminate|].
  cbn [exec exactLimbsEq body step].
  destruct (step p (exec p fuel) (sliceResolve 0 2 4 5) s) as [[ra a]|error] eqn:A; cbn [bind]; [|discriminate].
  destruct (slice_resolve_success p (exec p fuel) 0 2 4 5 s ra a ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) A)
    as [RA [SA BoundA]]; subst ra a; cbn [bind].
  set (a:=sliceResolveState s 0 4 5).
  destruct (step p (exec p fuel) (sliceResolve 1 2 6 7) a) as [[rb b]|error] eqn:B; cbn [bind]; [|discriminate].
  destruct (slice_resolve_success p (exec p fuel) 1 2 6 7 a rb b ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) B)
    as [RB [SB BoundB]]; subst rb b; cbn [bind].
  set (b:=sliceResolveState a 1 6 7).
  assert (Resolved:LimbsResolved b).
  { repeat split; try reflexivity; assumption. }
  destruct (step p (exec p fuel) limbsEqLoop b) as [[signal mid]|error] eqn:Loop; cbn [bind]; [|discriminate].
  assert (RunLoop:exec p (Datatypes.S fuel) limbsEqLoop b=Ok (signal,mid)) by exact Loop.
  destruct (limbs_loop p (Datatypes.S fuel) b signal mid Resolved RunLoop) as [Memory [[Signal Equal]|[Signal Different]]].
  - subst signal; cbn [step evalArgs evalE bind]; intro Run; injection Run as Signal State; subst r final.
    split; [exact Memory|].
    change (poolEq (heap s) (locals s 0) (locals s 1) (locals s 2) (locals s 3)=true) in Equal.
    rewrite Start in Equal; rewrite Equal; reflexivity.
  - subst signal; intro Run; injection Run as Signal State; subst r final; split; [exact Memory|].
    change (poolEq (heap s) (locals s 0) (locals s 1) (locals s 2) (locals s 3)=false) in Different.
    rewrite Start in Different; rewrite Different; reflexivity.
Qed.
Theorem limbs_invoke p name fuel s a b l values final : lookup p name=Some exactLimbsEq ->
  invoke p (exec p fuel) name [a;b;l] s=Ok (values,final) ->
  values=[if poolEq (heap s) a b l (W 0) then W 1 else W 0] /\ final=s.
Proof.
  intros Lookup Run; apply invoke_body with (fd:=exactLimbsEq) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]].
  destruct (limbs_function p fuel (State (heap s) (localsInit [a;b;l])) r last eq_refl Body) as [Memory Signal].
  subst r; cbn [retVal] in Values; split; [exact Values|].
  subst final; rewrite Memory; destruct s; reflexivity.
Qed.
Print Assumptions limbs_function.
Print Assumptions limbs_invoke.
End AguaLArenaLimbsFunction.
