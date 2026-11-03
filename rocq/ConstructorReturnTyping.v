(** Constructor result index fitting follows from the checked return type
    and the actual former's derived Pi membership. It is not an additional
    semantic hypothesis of accepted constructor installation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping SpineModel FlatPosMono FlatReading
  FieldWalkFacts FlatTeleAcc HoleMono HoleFrame CtorReturn InductiveValues.
Import ListNotations.
Unset Implicit Arguments.
Module ConstructorReturnTyping.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono ConstructorFieldWalk.
Module HM:=HoleMonotonicity.
Module HF:=MemberHoleFrames.
Module CR:=ConstructorReturnReading.
Module IV:=InductiveValues.
Module FT:=FlatTelescopeAccessibility.
Module T:=Tuples.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Lemma slots_piFields_fit:forall fs xs rho leaf f,
  SpineModel.Slots f xs->SpineModel.apps f xs<>pt->length xs=length fs->
  f ∈ˢ IV.piFields C M H cval env phi rho fs leaf->HM.SpineFit cval env phi rho fs xs.
Proof.
  induction fs as[|a fs ih];intros[|x xs]rho leaf f hs hn hl hf;cbn[length]in hl;try discriminate;[exact I|].
  cbn[IV.piFields]in hf;destruct(@SpineModel.slots_typed_cons V ST f x xs(interp cval env phi rho a)_ hs hn hf)as[hx[hslots[hmem hne]]].
  split;[exact hx|apply(ih xs(push x rho)leaf(app f x)hslots hne ltac:(lia)hmem)].
Qed.
Theorem fieldsD_tail_type:forall ops ctx prog,WhnfTypeReading cval env phi ops ->
  forall n dep crest kinds ads nds rest,FieldsD ops env ctx prog n dep crest kinds ads nds rest ->
  Scoped dep crest->forall rho,TypeAt cval env phi rho dep crest ->forall xs,
  HM.SpineFit cval env phi rho(FT.readFields dep nds)xs ->
  TypeAt cval env phi(HM.consList xs rho)(dep+n)rest.
Proof.
  intros ops ctx prog hwh n dep crest kinds ads nds rest hd;induction hd;intros hs rho ht[|x xs]hfit;
    cbn[FT.readFields HM.SpineFit]in hfit;try contradiction.
  - cbn[HM.consList];rewrite Nat.add_0_r;exact ht.
  - destruct hfit as[hx hxs];assert(ha:Scoped dep a)by(destruct hs;unfold Scoped;simpl in *;lia).
    destruct ht as[hw ht];cbn[readAt closeN WellDenoted]in hw;destruct hw as[hwa[hta[hwb htb]]].
    pose proof(proj2(FlatPositivityReading.flatD_typeReading C M H cval env phi ops ctx prog hwh dep 0 a kind nf H0 ha rho(conj hwa hta)))as he.
    change(x ∈ˢ interp cval env phi rho(readAt dep nf))in hx;unfold ST in hx;rewrite <-he in hx.
    change(TypeAt cval env phi(HM.consList xs(push x rho))(dep+S n)rest).
    replace(dep+S n)with(S dep+n)by lia;apply IHhd;[apply scoped_open_body;exact hs| |exact hxs].
    unfold TypeAt,readAt;rewrite(closeN_open_binder b dep a 0 ltac:(destruct hs;simpl in *;lia)ltac:(destruct hs;simpl in *;lia));split;[apply hwb|apply htb];exact hx.
Qed.
Theorem member_return_fit:forall w np k n u ids params x m rest ty xs,
  T.InTupleSpace C M w k(HF.indices C M H cval env phi u ids params)x ->
  m<k->length xs=n->getAppFn rest=EFVar(np+m)ty->length(getAppArgs rest)=length(ids m)->
  TypeAt cval env phi(HM.consList xs(HF.frame C M H cval env phi k u ids params x))(np+k+n)rest ->
  HM.SpineFit cval env phi params(ids m)
    (map(interp cval env phi(HM.consList xs(HF.frame C M H cval env phi k u ids params x)))
      (map(readAt(np+k+n))(getAppArgs rest))).
Proof.
  intros w np k n u ids params x m rest ty xs hspace hm hlen hh har[hw ht].
  assert(hhead:interp cval env phi(HM.consList xs(HF.frame C M H cval env phi k u ids params x))
    (readAt(np+k+n)(getAppFn rest))=HF.holeVal C M H cval env phi u ids params x m).
  { rewrite hh;cbn[readAt closeN interp];rewrite CR.consList_high by lia.
    replace(0+(np+k+n-1-(np+m))-length xs)with(k-1-m)by lia;apply HF.frame_hole;exact hm. }
  rewrite(readAt_appFn rest(np+k+n))in hw.
  destruct(@SpineModel.wellDenoted_spine_inv V ST cval env phi _ _ _ hw)as[_[_ hslots]].
  rewrite hhead in hslots.
  apply(slots_piFields_fit(ids m)_ params(fun _=>typeU w)(HF.holeVal C M H cval env phi u ids params x m)hslots).
  - intro he;apply(@IsTy_ne_pt V ST _ ht);rewrite(readAt_appFn rest(np+k+n)),SpineModel.interp_apps,hhead;exact he.
  - rewrite !length_map;exact har.
  - exact(IV.formerValue_mem C M H cval env phi w k u ids params x hspace m hm).
Qed.
End Reading.
End ConstructorReturnTyping.
Print Assumptions ConstructorReturnTyping.member_return_fit.
