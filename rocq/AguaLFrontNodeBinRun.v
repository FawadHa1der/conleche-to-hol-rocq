(** Complete actual node_bin equation, with no supplied successful getters
    or arena constructor outcomes. Both real reads feed the real constructor. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLCallReframe AguaLRestoreStep AguaLFrontNodeBinCode.
Import ListNotations X64Words AguaL AguaLCallReframe AguaLRestoreStep AguaLFrontNodeBinCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNodeBinRun.
Definition nodeBinConstructor (appName lamName forallName:string) tag:=
 if eqb tag(W 10)then appName else if eqb tag(W 11)then lamName else forallName.
Definition nodeBinRun p k getName appName lamName forallName tag a b s:=
 r<-invoke p k getName[a]s;;let '(leftValues,afterLeft):=r in
 r<-invoke p k getName[b]afterLeft;;let '(rightValues,afterRight):=r in
 firstCallResult(invoke p k(nodeBinConstructor appName lamName forallName tag)[hd(W 0)leftValues;hd(W 0)rightValues]afterRight).
Local Opaque word byte U W eqb invoke exec.
Lemma node_bin_call_return p k name s ls a b:
 ls 3%nat=a->ls 4%nat=b->
 restoreStep p k(Seq(Call[5%nat]name[Var 3;Var 4])(Return[Var 5]))s ls=
 firstCallResult(invoke p k name[a;b]s).
Proof.
 intros A B;rewrite(restore_call p k[5%nat]name[Var 3;Var 4](Return[Var 5])s ls[a;b])
 by(cbn[evalArgs evalE bind locals];now rewrite A,B).
 destruct(invoke p k name[a;b]s)as[[values after]|error];cbn[bind firstCallResult];[|reflexivity].
 apply restore_return;reflexivity.
Qed.
Lemma node_bin_tail_run p k appName lamName forallName s ls tag a b:
 ls 0%nat=tag->ls 3%nat=a->ls 4%nat=b->
 restoreStep p k(nodeBinTail appName lamName forallName)s ls=
 firstCallResult(invoke p k(nodeBinConstructor appName lamName forallName tag)[a;b]s).
Proof.
 intros Tag A B;unfold nodeBinTail,nodeBinSelect,nodeBinConstructor.
 rewrite(restore_ite_sequence p k(Compare Eq(Var 0)(Const(W 10)))
 (Call[5%nat]appName[Var 3;Var 4])
 (Ite(Compare Eq(Var 0)(Const(W 11)))(Call[5%nat]lamName[Var 3;Var 4])(Call[5%nat]forallName[Var 3;Var 4]))
 (Return[Var 5])s ls(eqb tag(W 10)))by(cbn[evalC evalE evalCmp bind locals];now rewrite Tag).
 destruct(eqb tag(W 10));[apply node_bin_call_return;assumption|].
 rewrite(restore_ite_sequence p k(Compare Eq(Var 0)(Const(W 11)))
 (Call[5%nat]lamName[Var 3;Var 4])(Call[5%nat]forallName[Var 3;Var 4])(Return[Var 5])s ls(eqb tag(W 11)))
 by(cbn[evalC evalE evalCmp bind locals];now rewrite Tag).
 destruct(eqb tag(W 11));apply node_bin_call_return;assumption.
Qed.
Theorem node_bin_run p fuel name getName appName lamName forallName s tag a b:
 lookup p name=Some(exactNodeBin getName appName lamName forallName)->
 invoke p(exec p(Datatypes.S fuel))name[tag;a;b]s=
 nodeBinRun p(exec p fuel)getName appName lamName forallName tag a b s.
Proof.
 intro Lookup;unfold invoke at 1;rewrite Lookup.
 change(restoreStep p(exec p fuel)(nodeBinBody getName appName lamName forallName)s(localsInit[tag;a;b])=
 nodeBinRun p(exec p fuel)getName appName lamName forallName tag a b s).
 unfold nodeBinBody,nodeBinRun.
 rewrite(restore_call p(exec p fuel)[3%nat]getName[Var 1]
 (Seq(Call[4%nat]getName[Var 2])(nodeBinTail appName lamName forallName))s(localsInit[tag;a;b])[a])by reflexivity.
 destruct(invoke p(exec p fuel)getName[a]s)as[[leftValues afterLeft]|error];cbn[bind];[|reflexivity].
 rewrite(restore_call p(exec p fuel)[4%nat]getName[Var 2](nodeBinTail appName lamName forallName)
 afterLeft(assignLocals(localsInit[tag;a;b])[3%nat]leftValues)[b])by reflexivity.
 destruct(invoke p(exec p fuel)getName[b]afterLeft)as[[rightValues afterRight]|error];cbn[bind];[|reflexivity].
 apply node_bin_tail_run;reflexivity.
Qed.
End AguaLFrontNodeBinRun.
Print Assumptions AguaLFrontNodeBinRun.node_bin_run.
