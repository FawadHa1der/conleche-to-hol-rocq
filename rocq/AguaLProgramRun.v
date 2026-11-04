(** The external source run is precisely the selected entry body with
    canonical argument locals, followed by result/heap projection. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import AguaL.
Set Implicit Arguments.
Module AguaLProgramRun.
Theorem run_lookup p fuel entry fd vs m : AguaL.lookup p entry=Some fd ->
  AguaL.run p fuel entry vs m=
  match AguaL.exec p fuel (AguaL.body fd) (AguaL.State m (AguaL.localsInit vs)) with
  | AguaL.Ok (signal,s)=>AguaL.Ok (AguaL.retVal signal,AguaL.heap s)
  | AguaL.Error e=>AguaL.Error e end.
Proof.
  intro Lookup; unfold AguaL.run,AguaL.invoke; rewrite Lookup; cbn [AguaL.heap].
  destruct (AguaL.exec p fuel (AguaL.body fd) (AguaL.State m (AguaL.localsInit vs))) as [[signal s]|e]; reflexivity.
Qed.
Theorem run_body_success p fuel entry fd vs m signal s : AguaL.lookup p entry=Some fd ->
  AguaL.exec p fuel (AguaL.body fd) (AguaL.State m (AguaL.localsInit vs))=AguaL.Ok (signal,s) ->
  AguaL.run p fuel entry vs m=AguaL.Ok (AguaL.retVal signal,AguaL.heap s).
Proof. intros Lookup Run; rewrite (@run_lookup p fuel entry fd vs m Lookup),Run; reflexivity. Qed.
Theorem run_body_error p fuel entry fd vs m e : AguaL.lookup p entry=Some fd ->
  AguaL.exec p fuel (AguaL.body fd) (AguaL.State m (AguaL.localsInit vs))=AguaL.Error e ->
  AguaL.run p fuel entry vs m=AguaL.Error e.
Proof. intros Lookup Run; rewrite (@run_lookup p fuel entry fd vs m Lookup),Run; reflexivity. Qed.
Print Assumptions run_lookup.
End AguaLProgramRun.
