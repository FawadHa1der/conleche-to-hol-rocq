(** The source node list's concrete projections. Zero denotes the own
    block; successor positions select the recorded family named by the
    actual positivity node, its instantiated levels and read-back frame. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockParts BlockPositivity OpenTyping HoleMono StoredLfpDatum StoredFamilySelection
  NestedPosDeriv SourcePosTree SourceNodeValuation.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeList.
Import BlockPositivity NestedPositivity OpenTyping.
Definition levelParams env n:=match Env_find env n with Some ci=>cv_lparams(toConstantVal ci)|None=>[]end.
Definition selected{V}(own:StoredLfpDatum.Data V)blocks env n:=
  match StoredFamilySelection.select env blocks n with Some datum=>datum|None=>own end.
Lemma selected_recorded:forall V(own:StoredLfpDatum.Data V)blocks env n,
  In own blocks->In(selected own blocks env n)blocks.
Proof.
  intros V own blocks env n own_recorded;unfold selected,StoredFamilySelection.select.
  destruct(Env_find env n)as[ci|];[destruct ci|];try exact own_recorded.
  destruct(find(fun datum=>list_Name_eqb(StoredLfpDatum.names datum)(caps_all caps))blocks)as[datum|]eqn:chosen;
    [exact(proj1(find_some _ _ chosen))|exact own_recorded].
Qed.
Definition datum{V}(own:StoredLfpDatum.Data V)blocks env(ns:list PosTree)b:=match b with
  |0=>own|S i=>selected own blocks env(keyName(SourcePosTree.key(nth i ns SourcePosTree.defaultTree)))end.
Definition levels env(ns:list PosTree)phi b:=match b with
  |0=>phi|S i=>let key:=SourcePosTree.key(nth i ns SourcePosTree.defaultTree)in
    UniverseCompare.substFn phi(levelParams env(keyName key))(keyLevels key)end.
Theorem datum_recorded:forall V(own:StoredLfpDatum.Data V)blocks env ns b,
  In own blocks->In(datum own blocks env ns b)blocks.
Proof. intros V own blocks env ns[|i]recorded;[exact recorded|apply selected_recorded;exact recorded]. Qed.
Section Frames.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(ctx:NestCtx)(phi:Name->nat)(base:nat->V)(xs:list V).
Definition nodeFrame t:=
  let d:=hiAt ctx(length(SourcePosTree.occurrence t))in
  let rho:=SourceNodeValuation.trueVal C M H cval env phi ctx base xs(SourcePosTree.occurrence t)in
  HoleMonotonicity.consList
    (map(fun e=>interp cval env phi rho(readAt d e))(keyArgs(SourcePosTree.key t)))
    (fun j=>rho(j+d)).
Definition frame(p:InductiveBlocks.BlockShape)(ns:list PosTree)b:=match b with
  |0=>HoleMonotonicity.consList(firstn(InductiveBlocks.bs_nP p)xs)base
  |S i=>nodeFrame(nth i ns SourcePosTree.defaultTree)end.
End Frames.
End SourceNodeList.
Print Assumptions SourceNodeList.datum_recorded.
