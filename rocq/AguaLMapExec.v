(** Full fuel-indexed execution correspondence for ConsLib variable renaming. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import AguaL AguaLMapSource AguaLMapState AguaLMapStep.
Import AguaL AguaLMapSource AguaLMapState AguaLMapStep.
Unset Implicit Arguments.
Module AguaLMapExec.
Theorem map_exec_correct p fuel f : Injective f -> forall c s t,Renamed f s t ->
  MapResult signal f (exec p fuel c s) (exec p fuel (mapS f c) t).
Proof.
  intro Inj; induction fuel as [|fuel IH]; intros c s t Rel; [reflexivity|].
  cbn [exec]; apply map_step_correct; [exact Inj|exact IH|exact Rel].
Qed.
Theorem map_exec_back p fuel f c s t r final : Injective f -> Renamed f s t ->
  exec p fuel (mapS f c) t=Ok (r,final) -> exists source,
  exec p fuel c s=Ok (r,source) /\ Renamed f source final.
Proof.
  intros Inj Frame Run; pose proof (map_exec_correct p fuel f Inj c s t Frame) as Sim.
  rewrite Run in Sim; destruct (exec p fuel c s) as [[sig source]|err] eqn:Source;
    cbn [MapResult] in Sim; [|contradiction].
  destruct Sim as [-> Related]; exists source; split; [reflexivity|exact Related].
Qed.
Definition pullLocals f s := State (heap s) (fun x=>locals s (f x)).
Theorem pull_renamed f s : Renamed f (pullLocals f s) s.
Proof. split; reflexivity. Qed.
Theorem map_exec_success p fuel f c s r t : Injective f ->
  exec p fuel (mapS f c) s=Ok (r,t) -> exists final,
  exec p fuel c (pullLocals f s)=Ok (r,final) /\ Renamed f final t.
Proof.
  intros Inj Run; pose proof (map_exec_correct p fuel f Inj c (pullLocals f s) s (pull_renamed f s)) as Sim.
  rewrite Run in Sim; destruct (exec p fuel c (pullLocals f s)) as [[sig final]|err] eqn:Source;
    cbn [MapResult] in Sim; [|contradiction].
  destruct Sim as [-> Frame]; exists final; split; [reflexivity|exact Frame].
Qed.
Print Assumptions map_exec_success.
End AguaLMapExec.
