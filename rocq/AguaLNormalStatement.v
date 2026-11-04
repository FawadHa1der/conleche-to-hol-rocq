(** Normal source statements, their exact success/error machine contract,
    and composition of actual sequence lowering. This interface is later
    discharged structurally; it is not an assumed machine certificate. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64Hoare X64ExitHoare AguaL AguaLBce AguaLGenContract AguaLCompileCond AguaLCompileContext AguaLCompileValues AguaLCompileStmt
  AguaLStableBases AguaLSteadyRegisters AguaLMemoryState AguaLMemoryContext.
Import ListNotations X64Hoare X64ExitHoare AguaLBce AguaLGenContract AguaLCompileCond AguaLCompileContext AguaLCompileValues AguaLCompileStmt
  AguaLStableBases AguaLSteadyRegisters AguaLMemoryState AguaLMemoryContext.
Set Implicit Arguments.
Module AguaLNormalStatement.
Definition NormalRefines c t path p fuel w l d budget s :=
  match AguaL.step p (AguaL.exec p fuel) s l with
  | AguaL.Ok (signal,l')=>signal=AguaL.Normal /\ Triple (compileS c path s) (fun u=>u=d)
      (fun u=>MemoryState (withFacts c (postF (boundsFacts c) s)) t w l' u budget /\ Steady c d u)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits (compileS c path s) "ca_error"%string (fun u=>u=d)
  end.
Theorem memory_skip c t path p fuel w l d budget : MemoryState c t w l d budget -> NormalRefines c t path p fuel w l d budget AguaL.Skip.
Proof.
  intro State; split; [reflexivity|]; cbn [compileS]; eapply triple_weaken with (P:=fun u=>u=d) (Q:=fun u=>u=d); [intros u Eq; exact Eq| |apply triple_nil].
  intros u Eq; subst u; split; [|apply steady_refl].
  replace (withFacts c (postF (boundsFacts c) AguaL.Skip)) with c by (destruct c; cbn [boundsFacts postF withFacts]; destruct boundsFacts0; reflexivity).
  exact State.
Qed.
Definition NormalSignal p fuel s := forall l,match AguaL.step p (AguaL.exec p fuel) s l with
  | AguaL.Ok (signal,_)=>signal=AguaL.Normal | AguaL.Error err=>err=AguaL.OutOfBounds end.
Theorem memory_sequence c t path p fuel w l d budget a b : tailCode c a b=None -> NormalSignal p fuel b ->
  NormalRefines c t (child path 1) p fuel w l d budget a ->
  (forall l' u,MemoryState (withFacts c (postF (boundsFacts c) a)) t w l' u budget ->
    NormalRefines (withFacts c (postF (boundsFacts c) a)) t (child path 2) p fuel w l' u budget b) ->
  NormalRefines c t path p fuel w l d budget (AguaL.Seq a b).
Proof.
  intros Tail Signals Left Right; unfold NormalRefines in *; cbn [AguaL.step].
  destruct (AguaL.step p (AguaL.exec p fuel) a l) as [[signal mid]|err] eqn:A.
  - destruct Left as [Signal Left]; subst signal; cbn [AguaL.bind].
    destruct (AguaL.step p (AguaL.exec p fuel) b mid) as [[signal last]|err] eqn:B.
    + split; [pose proof (Signals mid) as Signal; rewrite B in Signal; exact Signal|]; cbn [compileS]; rewrite Tail.
      eapply triple_bind; [exact Left|]; intros u [State Bases].
      specialize (Right mid u State); rewrite B in Right; destruct Right as [_ Correct].
      eapply triple_weaken; [intros v Eq; exact Eq| |exact Correct].
      intros v [State' Bases']; split.
      * rewrite postF_sequence; exact State'.
      * eapply steady_trans with (c':=withFacts c (postF (boundsFacts c) a)); [reflexivity|exact Bases|exact Bases'].
    + split.
      * pose proof (Signals mid) as Error; rewrite B in Error; exact Error.
      * cbn [compileS]; rewrite Tail; eapply exits_prefix; [exact Left|].
        intros u [State Bases]; specialize (Right mid u State); rewrite B in Right; exact (proj2 Right).
  - destruct Left as [Err Exit]; cbn [AguaL.bind]; split; [exact Err|cbn [compileS]; rewrite Tail; apply exits_suffix,Exit].
Qed.
Print Assumptions memory_sequence.
End AguaLNormalStatement.
