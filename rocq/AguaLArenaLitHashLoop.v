(** Complete successful execution of the original FNV loop equals the
    defined finite fold over checked, tier-tagged pool words. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPoolHash AguaLArenaStringReadCode AguaLArenaLitHashStep.
Import X64Words AguaL AguaLArenaPoolHash AguaLArenaStringReadCode AguaLArenaLitHashStep.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLitHashLoop.
Local Opaque U W.
Theorem lit_hash_loop p fuel s r final : HashResolved s -> exec p fuel litHashLoop s=Ok (r,final) ->
  heap final=heap s /\ r=Normal /\ locals final 3=hashAt s.
Proof.
  revert s r final; induction fuel as [|fuel IH]; intros s r final Res Run; [discriminate|].
  change (step p (exec p fuel) litHashLoop s=Ok (r,final)) in Run.
  unfold litHashLoop in Run; cbn [step evalC evalCmp evalE bind] in Run.
  destruct (U (locals s 2)<?U (locals s 1)) eqn:Guard; cbn [bind] in Run.
  - apply Z.ltb_lt in Guard.
    destruct (step p (exec p fuel) litHashBody s) as [[signal mid]|error] eqn:Body; cbn [bind] in Run; [|discriminate].
    destruct (lit_hash_body p (exec p fuel) s signal mid Res Guard Body) as [Signal State].
    subst signal mid; change (exec p fuel litHashLoop (hashAdvance s)=Ok (r,final)) in Run.
    destruct (IH (hashAdvance s) r final (hash_advance_resolved s Res) Run) as [Memory [Signal Value]].
    split; [exact Memory|split; [exact Signal|rewrite hash_advance_model by exact Guard;exact Value]].
  - apply Z.ltb_ge in Guard; injection Run as Signal State; subst r final; split; [reflexivity|split; [reflexivity|]].
    unfold hashAt; symmetry; apply pool_hash_end; exact Guard.
Qed.
Print Assumptions lit_hash_loop.
End AguaLArenaLitHashLoop.
