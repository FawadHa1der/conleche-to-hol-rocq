(** Source-only draft: the actual recursive DLP-to-EREC copy and its fuel
    model. The source load and destination bound remain in the execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import X64CompilerBin.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLArenaMemory.
From ConLeche Require Import AguaLFrontIdGet.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLDlpCopy.
Definition mask32 w:=evalBin BAnd w(W 4294967295).
Definition copyBody name:=
 Seq(Ite(Compare Eq(Var 2)(Const(W 0)))(Return[Const(W 0)])Skip)
 (Seq(St64 136(Var 0)(Binary BAnd(Ld64 68(Var 1))(Const(W 4294967295))))
 (Seq(Call[3%nat]name[Binary BAdd(Var 0)(Const(W 1));
  Binary BAdd(Var 1)(Const(W 1));Binary BSub(Var 2)(Const(W 1))])
 (Return[Const(W 0)]))).
Definition copyFunction name:=FunDecl 3 4(copyBody name).
Fixpoint copyMemory fuel m destination source amount:=match fuel with
| O=>None
| Datatypes.S k=>if X64Words.eqb amount(W 0)then Some m else
 copyMemory k(set64 m(tier0 136)destination(mask32(readWord m(tier0 68)source)))
  (add destination(W 1))(add source(W 1))(sub amount(W 1))
end.
Local Opaque U W add sub ld64 bound set64 readWord.
Theorem execution p fuel name s destination source amount values final:
 lookup p name=Some(copyFunction name)->
 invoke p(exec p fuel)name[destination;source;amount]s=Ok(values,final)->
 values=[W 0]/\locals final=locals s/\
 copyMemory fuel(heap s)destination source amount=Some(heap final).
Proof.
 intro Lookup;revert s destination source amount values final.
 induction fuel as[|fuel IH];intros s destination source amount values final Run.
 - unfold invoke in Run;rewrite Lookup in Run;discriminate.
 - unfold invoke at 1 in Run;rewrite Lookup in Run.
   cbn[copyFunction body exec copyBody step evalC evalE evalCmp evalArgs bind
    locals localsInit nth heap setLoc setHeap Nat.eqb]in Run.
   destruct(X64Words.eqb amount(W 0))eqn:Empty;
    cbn[bind step evalArgs evalE locals localsInit nth heap setLoc setHeap Nat.eqb]in Run.
   + injection Run as Values Final;subst values final;split;[reflexivity|split;[reflexivity|]].
     cbn[copyMemory];rewrite Empty;reflexivity.
   + destruct(ld64(heap s)(tier0 68)source)as[value|error]eqn:Read;
      cbn[bind heap locals setLoc localsInit nth Nat.eqb]in Run;[|discriminate].
     destruct(bound destination(words(heap s)(tier0 136)))eqn:Room;
      cbn[bind heap locals setHeap setLoc localsInit nth Nat.eqb]in Run;[|discriminate].
     match type of Run with
     |context[invoke p ?interpreter name ?arguments ?start]=>
       change interpreter with(exec p fuel)in Run;
       destruct(invoke p(exec p fuel)name arguments start)as[[tailValues called]|error]eqn:Call;
       cbn[bind]in Run;[|discriminate];
       pose proof(IH start(add destination(W 1))(add source(W 1))(sub amount(W 1))tailValues called Call)
        as(TailValues & TailLocals & TailMemory)
     end.
     cbn[bind step evalArgs evalE setLocs setLoc locals hd tl heap Nat.eqb]in Run.
     injection Run as Values Final;subst values final;split;[reflexivity|split;[reflexivity|]].
     cbn[copyMemory];rewrite Empty.
     rewrite(front_id_ld64(heap s)(tier0 68)source value Read).
     exact TailMemory.
Qed.
End AguaLDlpCopy.
Print Assumptions AguaLDlpCopy.execution.
