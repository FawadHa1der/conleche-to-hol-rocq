(** Project just the linked blocks used by the initial reader. The
    address of each block follows from the checked segment sizes. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64SetupStoreBytes X64LinkedBlocks
  X64LinkSegments X64CheckerLink X64RomMappedChunk AguaLCheckerImage.
From ConLeche Require Import X64CheckerGroup000 X64CheckerSegment000.
From ConLeche Require Import X64CheckerGroup001 X64CheckerSegment001.
From ConLeche Require Import X64CheckerGroup002 X64CheckerSegment002.
From ConLeche Require Import X64CheckerGroup003 X64CheckerSegment003.
From ConLeche Require Import X64CheckerGroup004 X64CheckerSegment004.
From ConLeche Require Import X64CheckerGroup005 X64CheckerSegment005.
From ConLeche Require Import X64CheckerGroup006 X64CheckerSegment006.
From ConLeche Require Import X64CheckerGroup007 X64CheckerSegment007.
From ConLeche Require Import X64CheckerGroup008 X64CheckerSegment008.
From ConLeche Require Import X64CheckerGroup009 X64CheckerSegment009.
From ConLeche Require Import X64CheckerGroup010 X64CheckerSegment010.
From ConLeche Require Import X64CheckerGroup011 X64CheckerSegment011.
From ConLeche Require Import X64CheckerGroup012 X64CheckerSegment012.
From ConLeche Require Import X64CheckerGroup013 X64CheckerSegment013.
From ConLeche Require Import X64CheckerGroup014 X64CheckerSegment014.
From ConLeche Require Import X64CheckerGroup015 X64CheckerSegment015.
From ConLeche Require Import X64CheckerGroup016 X64CheckerSegment016.
From ConLeche Require Import X64CheckerGroup017 X64CheckerSegment017.
From ConLeche Require Import X64CheckerGroup018 X64CheckerSegment018.
From ConLeche Require Import X64CheckerGroup019 X64CheckerSegment019.
From ConLeche Require Import X64CheckerGroup020 X64CheckerSegment020.
From ConLeche Require Import X64CheckerGroup021 X64CheckerSegment021.
From ConLeche Require Import X64CheckerGroup022 X64CheckerSegment022.
From ConLeche Require Import X64CheckerGroup023 X64CheckerSegment023.
From ConLeche Require Import X64CheckerGroup024 X64CheckerSegment024.
From ConLeche Require Import X64CheckerGroup025 X64CheckerSegment025.
From ConLeche Require Import X64CheckerGroup026 X64CheckerSegment026.
From ConLeche Require Import X64CheckerGroup027 X64CheckerSegment027.
From ConLeche Require Import X64CheckerGroup028 X64CheckerSegment028.
From ConLeche Require Import X64CheckerGroup029 X64CheckerSegment029.
From ConLeche Require Import X64CheckerGroup030 X64CheckerSegment030.
From ConLeche Require Import X64CheckerGroup031 X64CheckerSegment031.
From ConLeche Require Import X64CheckerGroup032 X64CheckerSegment032.
From ConLeche Require Import X64CheckerGroup033 X64CheckerSegment033.
From ConLeche Require Import X64CheckerGroup034 X64CheckerSegment034.
From ConLeche Require Import X64CheckerGroup035 X64CheckerSegment035.
From ConLeche Require Import X64CheckerGroup036 X64CheckerSegment036.
Import ListNotations X64Words X64 X64SetupStoreBytes X64LinkedBlocks
  X64LinkSegments X64RomMappedChunk AguaLCheckerImage.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ReaderChunks.
Local Opaque imageBytes blockBytes.

Lemma chunk_0000 b m :
  BytesAt m (W (1500476+b)) checkerText ->
  BytesAt m (W (1500476+b)) (blockBytes X64CheckerBytes0000.linkedBlock).
Proof.
  intro Present. change (At m b 1500476 checkerBlocks) in Present.
  unfold checkerBlocks in Present.
  unfold blocks000 in Present. cbn [app] in Present.
  exact (first _ _ _ _ _ Present).
Qed.

Lemma chunk_0043 b m :
  BytesAt m (W (1500476+b)) checkerText ->
  BytesAt m (W (1672617+b)) (blockBytes X64CheckerBytes0043.linkedBlock).
Proof.
  intro Present. change (At m b 1500476 checkerBlocks) in Present.
  unfold checkerBlocks in Present.
  pose proof (advance group003
    (advance group002
    (advance group001
    (advance group000 Present)))) as More.
  clear Present. rename More into Present.
  unfold blocks004 in Present. cbn [app] in Present.
  pose proof (advance_one one0040 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0041 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0042 Present) as More. clear Present. rename More into Present.
  exact (first _ _ _ _ _ Present).
Qed.

Lemma chunk_0065 b m :
  BytesAt m (W (1500476+b)) checkerText ->
  BytesAt m (W (1761080+b)) (blockBytes X64CheckerBytes0065.linkedBlock).
Proof.
  intro Present. change (At m b 1500476 checkerBlocks) in Present.
  unfold checkerBlocks in Present.
  pose proof (advance group005
    (advance group004
    (advance group003
    (advance group002
    (advance group001
    (advance group000 Present)))))) as More.
  clear Present. rename More into Present.
  unfold blocks006 in Present. cbn [app] in Present.
  pose proof (advance_one one0060 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0061 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0062 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0063 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0064 Present) as More. clear Present. rename More into Present.
  exact (first _ _ _ _ _ Present).
Qed.

Lemma chunk_0092 b m :
  BytesAt m (W (1500476+b)) checkerText ->
  BytesAt m (W (1823960+b)) (blockBytes X64CheckerBytes0092.linkedBlock).
Proof.
  intro Present. change (At m b 1500476 checkerBlocks) in Present.
  unfold checkerBlocks in Present.
  pose proof (advance group008
    (advance group007
    (advance group006
    (advance group005
    (advance group004
    (advance group003
    (advance group002
    (advance group001
    (advance group000 Present))))))))) as More.
  clear Present. rename More into Present.
  unfold blocks009 in Present. cbn [app] in Present.
  pose proof (advance_one one0090 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0091 Present) as More. clear Present. rename More into Present.
  exact (first _ _ _ _ _ Present).
Qed.

Lemma chunk_0093 b m :
  BytesAt m (W (1500476+b)) checkerText ->
  BytesAt m (W (1826541+b)) (blockBytes X64CheckerBytes0093.linkedBlock).
Proof.
  intro Present. change (At m b 1500476 checkerBlocks) in Present.
  unfold checkerBlocks in Present.
  pose proof (advance group008
    (advance group007
    (advance group006
    (advance group005
    (advance group004
    (advance group003
    (advance group002
    (advance group001
    (advance group000 Present))))))))) as More.
  clear Present. rename More into Present.
  unfold blocks009 in Present. cbn [app] in Present.
  pose proof (advance_one one0090 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0091 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0092 Present) as More. clear Present. rename More into Present.
  exact (first _ _ _ _ _ Present).
Qed.

Lemma chunk_0094 b m :
  BytesAt m (W (1500476+b)) checkerText ->
  BytesAt m (W (1830125+b)) (blockBytes X64CheckerBytes0094.linkedBlock).
Proof.
  intro Present. change (At m b 1500476 checkerBlocks) in Present.
  unfold checkerBlocks in Present.
  pose proof (advance group008
    (advance group007
    (advance group006
    (advance group005
    (advance group004
    (advance group003
    (advance group002
    (advance group001
    (advance group000 Present))))))))) as More.
  clear Present. rename More into Present.
  unfold blocks009 in Present. cbn [app] in Present.
  pose proof (advance_one one0090 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0091 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0092 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0093 Present) as More. clear Present. rename More into Present.
  exact (first _ _ _ _ _ Present).
Qed.

Lemma chunk_0099 b m :
  BytesAt m (W (1500476+b)) checkerText ->
  BytesAt m (W (1842600+b)) (blockBytes X64CheckerBytes0099.linkedBlock).
Proof.
  intro Present. change (At m b 1500476 checkerBlocks) in Present.
  unfold checkerBlocks in Present.
  pose proof (advance group008
    (advance group007
    (advance group006
    (advance group005
    (advance group004
    (advance group003
    (advance group002
    (advance group001
    (advance group000 Present))))))))) as More.
  clear Present. rename More into Present.
  unfold blocks009 in Present. cbn [app] in Present.
  pose proof (advance_one one0090 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0091 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0092 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0093 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0094 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0095 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0096 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0097 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0098 Present) as More. clear Present. rename More into Present.
  exact (first _ _ _ _ _ Present).
Qed.

Lemma chunk_0222 b m :
  BytesAt m (W (1500476+b)) checkerText ->
  BytesAt m (W (2122216+b)) (blockBytes X64CheckerBytes0222.linkedBlock).
Proof.
  intro Present. change (At m b 1500476 checkerBlocks) in Present.
  unfold checkerBlocks in Present.
  pose proof (advance group021
    (advance group020
    (advance group019
    (advance group018
    (advance group017
    (advance group016
    (advance group015
    (advance group014
    (advance group013
    (advance group012
    (advance group011
    (advance group010
    (advance group009
    (advance group008
    (advance group007
    (advance group006
    (advance group005
    (advance group004
    (advance group003
    (advance group002
    (advance group001
    (advance group000 Present)))))))))))))))))))))) as More.
  clear Present. rename More into Present.
  unfold blocks022 in Present. cbn [app] in Present.
  pose proof (advance_one one0220 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0221 Present) as More. clear Present. rename More into Present.
  exact (first _ _ _ _ _ Present).
Qed.

Lemma chunk_0223 b m :
  BytesAt m (W (1500476+b)) checkerText ->
  BytesAt m (W (2124477+b)) (blockBytes X64CheckerBytes0223.linkedBlock).
Proof.
  intro Present. change (At m b 1500476 checkerBlocks) in Present.
  unfold checkerBlocks in Present.
  pose proof (advance group021
    (advance group020
    (advance group019
    (advance group018
    (advance group017
    (advance group016
    (advance group015
    (advance group014
    (advance group013
    (advance group012
    (advance group011
    (advance group010
    (advance group009
    (advance group008
    (advance group007
    (advance group006
    (advance group005
    (advance group004
    (advance group003
    (advance group002
    (advance group001
    (advance group000 Present)))))))))))))))))))))) as More.
  clear Present. rename More into Present.
  unfold blocks022 in Present. cbn [app] in Present.
  pose proof (advance_one one0220 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0221 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0222 Present) as More. clear Present. rename More into Present.
  exact (first _ _ _ _ _ Present).
Qed.

Lemma chunk_0279 b m :
  BytesAt m (W (1500476+b)) checkerText ->
  BytesAt m (W (2248797+b)) (blockBytes X64CheckerBytes0279.linkedBlock).
Proof.
  intro Present. change (At m b 1500476 checkerBlocks) in Present.
  unfold checkerBlocks in Present.
  pose proof (advance group026
    (advance group025
    (advance group024
    (advance group023
    (advance group022
    (advance group021
    (advance group020
    (advance group019
    (advance group018
    (advance group017
    (advance group016
    (advance group015
    (advance group014
    (advance group013
    (advance group012
    (advance group011
    (advance group010
    (advance group009
    (advance group008
    (advance group007
    (advance group006
    (advance group005
    (advance group004
    (advance group003
    (advance group002
    (advance group001
    (advance group000 Present))))))))))))))))))))))))))) as More.
  clear Present. rename More into Present.
  unfold blocks027 in Present. cbn [app] in Present.
  pose proof (advance_one one0270 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0271 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0272 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0273 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0274 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0275 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0276 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0277 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0278 Present) as More. clear Present. rename More into Present.
  exact (first _ _ _ _ _ Present).
Qed.

Lemma chunk_0280 b m :
  BytesAt m (W (1500476+b)) checkerText ->
  BytesAt m (W (2251181+b)) (blockBytes X64CheckerBytes0280.linkedBlock).
Proof.
  intro Present. change (At m b 1500476 checkerBlocks) in Present.
  unfold checkerBlocks in Present.
  pose proof (advance group027
    (advance group026
    (advance group025
    (advance group024
    (advance group023
    (advance group022
    (advance group021
    (advance group020
    (advance group019
    (advance group018
    (advance group017
    (advance group016
    (advance group015
    (advance group014
    (advance group013
    (advance group012
    (advance group011
    (advance group010
    (advance group009
    (advance group008
    (advance group007
    (advance group006
    (advance group005
    (advance group004
    (advance group003
    (advance group002
    (advance group001
    (advance group000 Present)))))))))))))))))))))))))))) as More.
  clear Present. rename More into Present.
  unfold blocks028 in Present. cbn [app] in Present.
  exact (first _ _ _ _ _ Present).
Qed.

Lemma chunk_0337 b m :
  BytesAt m (W (1500476+b)) checkerText ->
  BytesAt m (W (2380646+b)) (blockBytes X64CheckerBytes0337.linkedBlock).
Proof.
  intro Present. change (At m b 1500476 checkerBlocks) in Present.
  unfold checkerBlocks in Present.
  pose proof (advance group032
    (advance group031
    (advance group030
    (advance group029
    (advance group028
    (advance group027
    (advance group026
    (advance group025
    (advance group024
    (advance group023
    (advance group022
    (advance group021
    (advance group020
    (advance group019
    (advance group018
    (advance group017
    (advance group016
    (advance group015
    (advance group014
    (advance group013
    (advance group012
    (advance group011
    (advance group010
    (advance group009
    (advance group008
    (advance group007
    (advance group006
    (advance group005
    (advance group004
    (advance group003
    (advance group002
    (advance group001
    (advance group000 Present))))))))))))))))))))))))))))))))) as More.
  clear Present. rename More into Present.
  unfold blocks033 in Present. cbn [app] in Present.
  pose proof (advance_one one0330 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0331 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0332 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0333 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0334 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0335 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0336 Present) as More. clear Present. rename More into Present.
  exact (first _ _ _ _ _ Present).
Qed.

Lemma chunk_0338 b m :
  BytesAt m (W (1500476+b)) checkerText ->
  BytesAt m (W (2382906+b)) (blockBytes X64CheckerBytes0338.linkedBlock).
Proof.
  intro Present. change (At m b 1500476 checkerBlocks) in Present.
  unfold checkerBlocks in Present.
  pose proof (advance group032
    (advance group031
    (advance group030
    (advance group029
    (advance group028
    (advance group027
    (advance group026
    (advance group025
    (advance group024
    (advance group023
    (advance group022
    (advance group021
    (advance group020
    (advance group019
    (advance group018
    (advance group017
    (advance group016
    (advance group015
    (advance group014
    (advance group013
    (advance group012
    (advance group011
    (advance group010
    (advance group009
    (advance group008
    (advance group007
    (advance group006
    (advance group005
    (advance group004
    (advance group003
    (advance group002
    (advance group001
    (advance group000 Present))))))))))))))))))))))))))))))))) as More.
  clear Present. rename More into Present.
  unfold blocks033 in Present. cbn [app] in Present.
  pose proof (advance_one one0330 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0331 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0332 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0333 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0334 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0335 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0336 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0337 Present) as More. clear Present. rename More into Present.
  exact (first _ _ _ _ _ Present).
Qed.

Lemma chunk_0362 b m :
  BytesAt m (W (1500476+b)) checkerText ->
  BytesAt m (W (2436435+b)) (blockBytes X64CheckerBytes0362.linkedBlock).
Proof.
  exact (chunk_loaded b m).
Qed.
End X64ReaderChunks.
