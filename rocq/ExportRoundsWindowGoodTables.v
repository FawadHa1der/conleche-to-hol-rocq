(** Actual completed-window publication discharges the source GoodTabs contract. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax ExportRoundsCounterOrder ExportRoundsSelector ExportRoundsTagged ExportRoundsGood
 ExportRoundsPages ExportRoundsKeysRep ExportRoundsSegment ExportRoundsLaterContext ExportRoundsWindow
 ExportRoundsChunkOffsets ExportRoundsAssembly ExportRoundsWindowInvariant ExportRoundsWindowOrder
 ExportRoundsLookupWitness ExportRoundsWindowStore ExportRoundsWindowBinding ExportRoundsPublishedLookup
 ExportRoundsWindowPublication.
Import ListNotations ExportRoundsCounterOrder ExportRoundsSelector ExportRoundsTagged ExportRoundsGood ExportRoundsWindowInvariant.
Unset Implicit Arguments.
Module ExportRoundsWindowGoodTables.
Definition View P W P':=forall A(Sel:Sel A)j,ExportRoundsPages.get A(pages A Sel P')j=
 ExportRoundsPublishedLookup.pageView A(pages A Sel P)(ExportRoundsLaterContext.segment A Sel W)
 (atTable(ExportRoundsWindow.c0 W)(table A Sel))(atTable(ExportRoundsWindow.cEnd W)(table A Sel))j.
Lemma keep A(Sel:Sel A)P W P' j:View P W P'->j<atTable(ExportRoundsWindow.c0 W)(table A Sel)->
 tableAt(ExportRoundsPages.tabs P')(table A Sel)j=tableAt(ExportRoundsPages.tabs P)(table A Sel)j.
Proof.
 intros Lookup Low;rewrite !prior_at,Lookup;unfold ExportRoundsPublishedLookup.pageView.
 assert(Before:(j<?atTable(ExportRoundsWindow.c0 W)(table A Sel))=true)by(apply Nat.ltb_lt;exact Low).
 rewrite Before;reflexivity.
Qed.
Lemma value defaults width P bs W P' A(Sel:Sel A)j v:WinInv defaults width P bs W->View P W P'->
 atTable(ExportRoundsWindow.c0 W)(table A Sel)<=j->ExportRoundsPages.get A(pages A Sel P')j=Some v->
 Good(ExportRoundsChunkOffsets.winCtx width P(ExportRoundsWindow.c0 W)bs)j(inject A Sel v).
Proof.
 intros Inv Lookup Low Found;rewrite Lookup in Found;unfold ExportRoundsPublishedLookup.pageView in Found.
 assert(Before:(j<?atTable(ExportRoundsWindow.c0 W)(table A Sel))=false)by(apply Nat.ltb_ge;exact Low).
 rewrite Before in Found;destruct(j<?atTable(ExportRoundsWindow.cEnd W)(table A Sel));[|discriminate].
 destruct(ExportRoundsLookupWitness.get A _ j v Found)as[c[K[k[Key[Index Read]]]]].
 destruct(ExportRoundsWindowStore.store defaults width P bs W A Sel c k v Inv Read)as[K'[Key' GoodValue]].
 rewrite Key in Key';inversion Key';subst K'.
 rewrite(proj2(ExportRoundsKeysRep.idx_sound K j k Index))in GoodValue;exact GoodValue.
Qed.
Lemma good defaults width P bs W P' A(Sel:Sel A)j v:WinInv defaults width P bs W->View P W P'->
 atTable(ExportRoundsWindow.c0 W)(table A Sel)<=j->tableAt(ExportRoundsPages.tabs P')(table A Sel)j=Some v->
 Good(ExportRoundsChunkOffsets.winCtx width P(ExportRoundsWindow.c0 W)bs)j v.
Proof.
 intros Inv Lookup Low Found;rewrite prior_at in Found.
 destruct(ExportRoundsPages.get A(pages A Sel P')j)as[w|]eqn:Read;[|discriminate];injection Found as Equal;subst v.
 eapply value;[exact Inv|exact Lookup|exact Low|exact Read].
Qed.
Lemma full defaults width P bs W P' A(Sel:Sel A)p r j:WinInv defaults width P bs W->
 (forall c,c<length bs->ExportRoundsAssembly.fullAt W c=true)->View P W P'->
 nth_error(ExportRoundsChunkOffsets.chunkRecs width bs)p=Some r->idAt(table A Sel)r=Some j->
 exists v,tableAt(ExportRoundsPages.tabs P')(table A Sel)j=Some v.
Proof.
 intros Inv Full Lookup Found Id.
 destruct(ExportRoundsWindowBinding.binding defaults width P bs W A Sel p r j Inv Full Found Id)as[[Low High][v Read]].
 exists(inject A Sel v);rewrite prior_at,Lookup;unfold ExportRoundsPublishedLookup.pageView.
 assert(Before:(j<?atTable(ExportRoundsWindow.c0 W)(table A Sel))=false)by(apply Nat.ltb_ge;exact Low).
 assert(Inside:(j<?atTable(ExportRoundsWindow.cEnd W)(table A Sel))=true)by(apply Nat.ltb_lt;exact High).
 rewrite Before,Inside,Read;reflexivity.
Qed.
Theorem tables defaults width P bs W P':WinInv defaults width P bs W->
 (forall c,c<length bs->ExportRoundsAssembly.fullAt W c=true)->View P W P'->
 GoodTabs(ExportRoundsChunkOffsets.winCtx width P(ExportRoundsWindow.c0 W)bs)(ExportRoundsPages.tabs P').
Proof.
 intros Inv Full Lookup;constructor.
 - exact(ExportRoundsWindowOrder.increasing defaults width P bs W Inv).
 - intros t j Low;destruct t;[exact(keep Name Names P W P' j Lookup Low)|exact(keep Level Levels P W P' j Lookup Low)|exact(keep Expr Expressions P W P' j Lookup Low)].
 - intros t j v Low Found;destruct t;[exact(good defaults width P bs W P' Name Names j v Inv Lookup Low Found)|exact(good defaults width P bs W P' Level Levels j v Inv Lookup Low Found)|exact(good defaults width P bs W P' Expr Expressions j v Inv Lookup Low Found)].
 - intros t p r j Found Id;destruct t;[exact(full defaults width P bs W P' Name Names p r j Inv Full Lookup Found Id)|exact(full defaults width P bs W P' Level Levels p r j Inv Full Lookup Found Id)|exact(full defaults width P bs W P' Expr Expressions p r j Inv Full Lookup Found Id)].
Qed.
Theorem published defaults width P bs W owners:WinInv defaults width P bs W->
 (forall c,c<length bs->ExportRoundsAssembly.fullAt W c=true)->
 ExportRoundsWindowPublication.PriorInv P(ExportRoundsWindow.c0 W)->0<owners->
 GoodTabs(ExportRoundsChunkOffsets.winCtx width P(ExportRoundsWindow.c0 W)bs)
 (ExportRoundsPages.tabs(ExportRoundsWindowPublication.prior_after defaults P W owners)).
Proof.
 intros Inv Full Prior Owners;apply tables with(defaults:=defaults);[exact Inv|exact Full|].
 intros A Sel j;exact(proj2(ExportRoundsWindowPublication.publication defaults width P bs W owners Inv Full Prior Owners A Sel)j).
Qed.
End ExportRoundsWindowGoodTables.
Print Assumptions ExportRoundsWindowGoodTables.published.
