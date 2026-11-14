(** Old complete pages plus actual newly built pages preserve all rank lookups. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsPages ExportRoundsKeysFind ExportRoundsSegment ExportRoundsPageBuild ExportRoundsPageMeaning ExportRoundsPageLookup ExportRoundsPageSlices ExportRoundsPageArithmetic.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsPageSplice.
Definition lookup A(rows:list(list A))r:=match nth_error rows(r/4096)with
 |Some page=>nth_error page(r mod 4096)|None=>None end.
Definition splice A(prior:ExportRoundsPages.Pages A)lo news:=firstn(lo/4096)(ExportRoundsPages.pages prior)++news.
Lemma original A(prior:ExportRoundsPages.Pages A)r:lookup A(ExportRoundsPages.pages prior)r=ExportRoundsPages.atRank A prior r.
Proof. symmetry;apply ExportRoundsPages.page_index. Qed.
Theorem get A default(prior:ExportRoundsPages.Pages A)s lo hi r:lo<=hi->
 ExportRoundsKeysFind.Ordered(ExportRoundsSegment.starts s)->length(ExportRoundsSegment.tabs s)<length(ExportRoundsSegment.starts s)->
 lo/4096<=length(ExportRoundsPages.pages prior)->
 (forall j,j<lo->exists value,ExportRoundsPages.atRank A prior j=Some value)->
 lookup A(splice A prior lo(ExportRoundsPageSlices.pagesSlice A default prior s lo hi(lo/4096)((hi+4095)/4096)))r=
 if r<?lo then ExportRoundsPages.atRank A prior r else if r<?hi then
 Some(ExportRoundsPageBuild.value A default(ExportRoundsSegment.get A s r))else None.
Proof.
 intros Bounds Order Length Cover Full;pose proof(ExportRoundsPageArithmetic.page_rank 4096 r ltac:(lia))as[Rank Rem].
 assert(OldLength:length(firstn(lo/4096)(ExportRoundsPages.pages prior))=lo/4096)by(rewrite length_firstn;lia).
 unfold lookup,splice;destruct(r/4096<?lo/4096)eqn:Old.
 - apply Nat.ltb_lt in Old;rewrite nth_error_app1 by lia;rewrite nth_error_firstn.
   assert(PageTest:(r/4096<?lo/4096)=true)by(apply Nat.ltb_lt;exact Old);rewrite PageTest.
   assert(Before:(r<?lo)=true)by(apply Nat.ltb_lt;apply(ExportRoundsPageArithmetic.floor_before 4096 r lo ltac:(lia)Old));rewrite Before.
   symmetry;apply ExportRoundsPages.page_index.
 - apply Nat.ltb_ge in Old;rewrite nth_error_app2 by lia;rewrite OldLength.
   destruct(r/4096-lo/4096<?(hi+4095)/4096-lo/4096)eqn:New.
   + apply Nat.ltb_lt in New;rewrite ExportRoundsPageSlices.slot by exact New.
     replace(lo/4096+(r/4096-lo/4096))with(r/4096)by lia.
     rewrite ExportRoundsPageLookup.lookup by assumption;rewrite Rank.
     destruct(r<?lo)eqn:Before.
     * apply Nat.ltb_lt in Before;assert(Inside:(r<?hi)=true)by(apply Nat.ltb_lt;lia);rewrite Inside.
       unfold ExportRoundsPageMeaning.entry;assert(Test:(r<?lo)=true)by(apply Nat.ltb_lt;exact Before);rewrite Test.
       destruct(Full r Before)as[value Value];rewrite Value;reflexivity.
     * unfold ExportRoundsPageMeaning.entry;rewrite Before;reflexivity.
   + apply Nat.ltb_ge in New.
     assert(Missing:nth_error(ExportRoundsPageSlices.pagesSlice A default prior s lo hi(lo/4096)((hi+4095)/4096))(r/4096-lo/4096)=None).
     {apply nth_error_None;rewrite ExportRoundsPageSlices.size;exact New. }
     rewrite Missing.
     assert(Above:hi<=r).
     {pose proof(ExportRoundsPageArithmetic.ceiling 4096 hi(r/4096)ltac:(lia))as Ceiling.
      assert(NotPage:~r/4096<(hi+4095)/4096)by lia.
      assert(NotRank:~r/4096*4096<hi)by(intro H;apply NotPage;apply Ceiling;exact H);lia. }
     assert(OldTest:(r<?lo)=false)by(apply Nat.ltb_ge;lia).
     assert(NewTest:(r<?hi)=false)by(apply Nat.ltb_ge;lia);rewrite OldTest,NewTest;reflexivity.
Qed.
End ExportRoundsPageSplice.
Print Assumptions ExportRoundsPageSplice.get.
