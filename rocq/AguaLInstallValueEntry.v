(** Source-only draft: every intermediate invocation below is recovered
    from successful execution of the actual installer body. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import X64CompilerBin.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLStage.
From ConLeche Require Import AguaLInstallValueCode.
From ConLeche Require Import AguaLInstallValueGuard.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLInstallValueCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInstallValueEntry.
Definition entry s index view ciKind vgKind:=State(heap s)(localsInit[index;view;ciKind;vgKind]).
Local Opaque U W add ivGuard.
Theorem execution p fuel name ciName headerName guardName pushName groupName
 index view ciKind vgKind s values final:
 lookup p name=Some(ivFunction ciName headerName guardName pushName groupName)->
 invoke p(exec p fuel)name[index;view;ciKind;vgKind]s=Ok(values,final)->
 exists k ciValues first headerValues second guarded pushValues fourth groupValues fifth,
 fuel=Datatypes.S k/\
 invoke p(exec p k)ciName[index;ciKind](entry s index view ciKind vgKind)=Ok(ciValues,first)/\
 invoke p(exec p k)headerName[view;add(hd(W 0)ciValues)(W 1)]
  (setLocs first[4%nat]ciValues)=Ok(headerValues,second)/\
 step p(exec p k)(ivGuard guardName)(setLocs second[5%nat]headerValues)=Ok(Normal,guarded)/\
 invoke p(exec p k)pushName[view;hd(W 0)ciValues]guarded=Ok(pushValues,fourth)/\
 invoke p(exec p k)groupName[hd(W 0)ciValues;vgKind]
  (setLocs fourth[6%nat]pushValues)=Ok(groupValues,fifth)/\
 values=[hd(W 0)pushValues;hd(W 0)groupValues]/\
 final=State(heap fifth)(locals s).
Proof.
 intros Lookup Run;destruct fuel as[|fuel].
 - unfold invoke in Run;rewrite Lookup in Run;discriminate.
 - unfold invoke at 1 in Run;rewrite Lookup in Run.
   cbn[ivFunction body exec ivBody step evalArgs evalE bind locals localsInit nth heap]in Run.
   match type of Run with context[invoke p ?interpreter ciName ?arguments ?start]=>
    change interpreter with(exec p fuel)in Run;
    destruct(invoke p(exec p fuel)ciName arguments start)as[[ciValues first]|error]eqn:CI;
    cbn[bind]in Run;[|discriminate]
   end.
   change(invoke p(exec p fuel)ciName[index;ciKind](entry s index view ciKind vgKind)=Ok(ciValues,first))in CI.
   pose proof(@invoke_locals p(exec p fuel)ciName _ _ ciValues first CI)as FirstLocals.
   cbn[setLocs setLoc locals heap hd tl Nat.eqb step evalE evalArgs evalBin bind]in Run.
   rewrite FirstLocals in Run;cbn[entry locals localsInit nth evalBin bind]in Run.
   match type of Run with context[invoke p ?interpreter headerName ?arguments ?start]=>
    change interpreter with(exec p fuel)in Run;
    destruct(invoke p(exec p fuel)headerName arguments start)as[[headerValues second]|error]eqn:Header;
    cbn[bind]in Run;[|discriminate]
   end.
   pose proof(@invoke_locals p(exec p fuel)headerName _ _ headerValues second Header)as SecondLocals.
   match type of Run with context[step p ?interpreter(ivGuard guardName)?start]=>
    change interpreter with(exec p fuel)in Run;
    destruct(step p(exec p fuel)(ivGuard guardName)start)as[[signal guarded]|error]eqn:Guard;
    cbn[bind]in Run;[|discriminate]
   end.
   destruct(AguaLInstallValueGuard.normal_locals p(exec p fuel)guardName _ signal guarded Guard)
    as[Signal GuardLocals];subst signal.
   cbn[ivTail step evalE evalArgs bind]in Run.
   rewrite (GuardLocals 1%nat ltac:(discriminate)),(GuardLocals 4%nat ltac:(discriminate))in Run.
   cbn[setLocs setLoc locals hd tl Nat.eqb]in Run.
   rewrite SecondLocals in Run;cbn[setLocs setLoc locals hd tl Nat.eqb]in Run.
   rewrite FirstLocals in Run;cbn[entry locals localsInit nth]in Run.
   match type of Run with context[invoke p ?interpreter pushName ?arguments ?start]=>
    change interpreter with(exec p fuel)in Run;
    destruct(invoke p(exec p fuel)pushName arguments start)as[[pushValues fourth]|error]eqn:Push;
    cbn[bind]in Run;[|discriminate]
   end.
   pose proof(@invoke_locals p(exec p fuel)pushName _ _ pushValues fourth Push)as FourthLocals.
   cbn[step evalE evalArgs bind setLocs setLoc locals hd tl Nat.eqb]in Run.
   rewrite FourthLocals in Run.
   rewrite (GuardLocals 4%nat ltac:(discriminate)),(GuardLocals 3%nat ltac:(discriminate))in Run.
   cbn[setLocs setLoc locals hd tl Nat.eqb]in Run.
   rewrite SecondLocals in Run;cbn[setLocs setLoc locals hd tl Nat.eqb]in Run.
   rewrite FirstLocals in Run;cbn[entry locals localsInit nth]in Run.
   match type of Run with context[invoke p ?interpreter groupName ?arguments ?start]=>
    change interpreter with(exec p fuel)in Run;
    destruct(invoke p(exec p fuel)groupName arguments start)as[[groupValues fifth]|error]eqn:Group;
    cbn[bind]in Run;[|discriminate]
   end.
   pose proof(@invoke_locals p(exec p fuel)groupName _ _ groupValues fifth Group)as FifthLocals.
   cbn[step evalE evalArgs bind setLocs setLoc locals hd tl Nat.eqb]in Run.
   rewrite FifthLocals in Run;cbn[setLocs setLoc locals hd tl Nat.eqb]in Run.
   injection Run as Values Final.
   exists fuel,ciValues,first,headerValues,second,guarded,pushValues,fourth,groupValues,fifth.
   repeat split;first[assumption|reflexivity|exact(eq_sym Values)|exact(eq_sym Final)].
Qed.
End AguaLInstallValueEntry.
Print Assumptions AguaLInstallValueEntry.execution.
