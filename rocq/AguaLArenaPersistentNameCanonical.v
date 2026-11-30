(** Persistent name stores already map every node key to its own handle.
    With scratch views closed, this makes each physical name node canonical;
    a second decoded handle for the same node must be identical. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaHandleWords AguaLArenaHandleNarrowEta
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaPairFind
 AguaLArenaNameGraph AguaLArenaNameGraphAppend AguaLArenaNameGraphView AguaLArenaNameStores
 AguaLArenaNullaryAppend AguaLArenaFingerprintGrowth AguaLArenaNameStringRelation AguaLArenaNameNumberRelation.
Import X64Words AguaL AguaLArenaHandle AguaLArenaHandleWords AguaLArenaHandleNarrowEta
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaPairFind
 AguaLArenaNameGraph AguaLArenaNameGraphAppend AguaLArenaNameGraphView AguaLArenaNameStores
 AguaLArenaNullaryAppend AguaLArenaFingerprintGrowth AguaLArenaNameStringRelation AguaLArenaNameNumberRelation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPersistentNameCanonical.
Definition nodeLookup rows node:=match node with
 |NodeAnon=>find(fun(_ _:unit)=>true)(anonRows rows)tt
 |NodeStr parent component=>find nameStrEq(strRows rows)(parent,component)
 |NodeNum parent number=>find pairEq(numRows rows)(parent,number)end.
Local Opaque U W.
Theorem node_lookup graph m h node:NameStores graph m->nameScratchOpen graph=false->
 nameView graph h=Some node->nodeLookup(persistentNames graph)node=Some(decode h).
Proof.
 intros[Observed[Anon[Str Num]]]Closed View.
 unfold nameView in View;destruct(U h<?hmodulus)eqn:Fit;[apply Z.ltb_lt in Fit|discriminate].
 destruct(negb(isWide(@decode NameKind h))&&((tier(@decode NameKind h)=?0)||nameScratchOpen graph))eqn:Open;[|discriminate].
 rewrite Closed,Bool.orb_false_r in Open;apply Bool.andb_true_iff in Open;destruct Open as[Shape Tier].
 apply Bool.negb_true_iff in Shape;apply Z.eqb_eq in Tier.
 unfold nameRowsAt in View;rewrite Tier,Z.eqb_refl in View.
 pose proof(narrow_word_eta NameKind h Fit Shape)as Eta;rewrite Tier in Eta.
 destruct(narrow_field_bounds NameKind(@decode NameKind h)Shape)as[TagBound[TierBound IndexBound]].
 assert(IndexWord:U(W(index(@decode NameKind h)))=index(@decode NameKind h)).
 { rewrite U_W,Z.mod_small;[reflexivity|unfold wordModulus;lia]. }
 unfold nameNodeAt in View;destruct(tag(@decode NameKind h)=?0)eqn:AnonTag.
 - apply Z.eqb_eq in AnonTag;rewrite AnonTag in Eta.
   destruct(nth_error(nodes(anonRows(persistentNames graph)))(Z.to_nat(index(@decode NameKind h))))as[[]|]eqn:Row;[|discriminate].
   cbn[option_map]in View;injection View as <-;cbn[nodeLookup].
   unfold NullaryStore,StoreRelation in Anon;destruct Anon as[_[_[Persistent _]]].
   unfold TierRelation in Persistent;destruct Persistent as[_[_[_[_[Forward _]]]]].
   specialize(Forward(W(index(@decode NameKind h)))tt);rewrite IndexWord in Forward.
   specialize(Forward Row);change(find(fun(_ _:unit)=>true)(anonRows(persistentNames graph))tt=Some(decode(narrowWord(W 0)(W 0)(W(index(@decode NameKind h))))))in Forward.
   rewrite Eta in Forward;exact Forward.
 - destruct(tag(@decode NameKind h)=?1)eqn:StrTag.
   + apply Z.eqb_eq in StrTag;rewrite StrTag in Eta.
     destruct(nth_error(nodes(strRows(persistentNames graph)))(Z.to_nat(index(@decode NameKind h))))as[[parent component]|]eqn:Row;[|discriminate].
     cbn[option_map fst snd]in View;injection View as <-;cbn[nodeLookup].
     unfold NameStringStore,FingerprintStore,StoreRelation in Str;destruct Str as[_[_[Persistent _]]].
     unfold TierRelation in Persistent;destruct Persistent as[_[_[_[_[Forward _]]]]].
     specialize(Forward(W(index(@decode NameKind h)))(parent,component));rewrite IndexWord in Forward.
     specialize(Forward Row);change(find nameStrEq(strRows(persistentNames graph))(parent,component)=Some(decode(narrowWord(W 1)(W 0)(W(index(@decode NameKind h))))))in Forward.
     rewrite Eta in Forward;exact Forward.
   + destruct(tag(@decode NameKind h)=?2)eqn:NumTag;[|discriminate].
     apply Z.eqb_eq in NumTag;rewrite NumTag in Eta.
     destruct(nth_error(nodes(numRows(persistentNames graph)))(Z.to_nat(index(@decode NameKind h))))as[[parent number]|]eqn:Row;[|discriminate].
     cbn[option_map fst snd]in View;injection View as <-;cbn[nodeLookup].
     unfold NameNumberStore,FingerprintStore,StoreRelation in Num;destruct Num as[_[_[Persistent _]]].
     unfold TierRelation in Persistent;destruct Persistent as[_[_[_[_[Forward _]]]]].
     specialize(Forward(W(index(@decode NameKind h)))(parent,number));rewrite IndexWord in Forward.
     specialize(Forward Row);change(find pairEq(numRows(persistentNames graph))(parent,number)=Some(decode(narrowWord(W 2)(W 0)(W(index(@decode NameKind h))))))in Forward.
     rewrite Eta in Forward;exact Forward.
Qed.
Theorem view_injective graph m x y node:NameStores graph m->nameScratchOpen graph=false->
 nameView graph x=Some node->nameView graph y=Some node->x=y.
Proof.
 intros Stores Closed X Y;pose proof(node_lookup graph m x node Stores Closed X)as First;
 pose proof(node_lookup graph m y node Stores Closed Y)as Second.
 apply(decode_injective NameKind x y);[eapply name_view_fit;exact X|eapply name_view_fit;exact Y|congruence].
Qed.
End AguaLArenaPersistentNameCanonical.
Print Assumptions AguaLArenaPersistentNameCanonical.view_injective.
