[English](MAP.md) | **Italiano**

# La mappa: Il dibattito sul calcolo socialista - Mises, Taylor, Lange, Hayek

Questa pagina è una vista di ciò che Lean ha verificato per [questo dibattito](README.it.md). Non è un verdetto sulla questione:
nessuna parte è segnata come quella che ha ragione, e un colore non indica mai una parte. La produce `tools/map.py` dai
teoremi verificati e da [`map.tsv`](map.tsv), dove una persona ha scritto le frasi brevi e ha detto quali premesse
contano come una sola.

Mettere da parte una premessa non dice che è falsa, e una conclusione lasciata aperta non è confutata. Quali premesse
siano vere non si decide qui.

## Dove le parti si separano

```mermaid
flowchart LR
  subgraph point_1["Punto 1 - Se il calcolo abbia bisogno di prezzi di mercato o di un indice delle alternative (A0162)"]
    direction LR
    noMarketPriceNoCalc["Mises 1920, AFFERMATA NEL TESTO (F0195)<br/>Senza prezzi di mercato non c'è calcolo.<br/>(noPricing)"]:::disputed
    noMarketPrice["Lange 1938, Mises 1920, AFFERMATA NEL TESTO (F0197, F0195)<br/>Un ordinamento socialista non ha prezzi di mercato per i beni capitali.<br/>(noMarketPrice)"]:::plain
    indexGiven["Lange 1938, AFFERMATA NEL TESTO (F0197)<br/>Un ordinamento socialista ha un indice delle alternative.<br/>(indexGiven)"]:::disputed
    indexEnough["Lange 1938, RICOSTRUITA (F0197)<br/>Dove l'indice è dato c'è calcolo, se sono date anche le preferenze e le risorse.<br/>(indexEnough)"]:::disputed
    orderSocialist["DEFINIZIONE<br/>L'ordinamento di cui si parla è socialista.<br/>(socialist)"]:::plain
    clashIndex{{"NON POSSONO VALERE TUTTE<br/>KC3_both_sides"}}:::clash
    noCalculationWide(["Dalle premesse di Lange 1938, Mises 1920:<br/>La conclusione di Mises, con prezzo in senso ampio: nessun ordinamento socialista può calcolare."]):::plain
    noMarketPriceNoCalc --- clashIndex
    noMarketPrice --- clashIndex
    indexGiven --- clashIndex
    indexEnough --- clashIndex
    orderSocialist --- clashIndex
    noMarketPrice -->|"A0162, 2 premesse non disegnate"| noCalculationWide
  end
  classDef plain fill:#ffffff,stroke:#222222,color:#111111
  classDef disputed fill:#ffffff,stroke:#222222,stroke-width:3px,color:#111111
  classDef added fill:#ececea,stroke:#4a4a4a,stroke-dasharray: 5 5,color:#4a4a4a
  classDef clash fill:#f6e2e2,stroke:#8a1c1c,stroke-width:2px,color:#8a1c1c
```

- <a id="point-1"></a>**Punto 1, Se il calcolo abbia bisogno di prezzi di mercato o di un indice delle alternative**: Lean ha dimostrato, in `KC3_both_sides` (A0162), che le 5 affermazioni unite al riquadro a sei lati non possono valere tutte.

## Dove non si separano due parti

Lean ha dimostrato che le premesse di ciascun punto qui sotto non possono valere tutte. Quelle attribuite a qualcuno
sono attribuite alla stessa parte: le altre non sono di nessuno, o sono una lettura nostra. Il punto non è quindi un
disaccordo fra due parti.

```mermaid
flowchart LR
  subgraph point_2["Punto 2 - La frase di Mises sul calcolo, letta senza il limite che egli le pone, e lo stato statico (A0160)"]
    direction LR
    everyOrder["UNA LETTURA NOSTRA, RICOSTRUITA (F0195)<br/>In ogni ordinamento, anche statico, senza calcolo non c'è economia. Mises esclude questa lettura.<br/>(everyOrder)"]:::plain
    staticCase["Mises 1920, AFFERMATA NEL TESTO (F0195)<br/>Un ordinamento socialista statico, razionale senza calcolare, è concepibile, benché impossibile nella realtà.<br/>(staticCase)"]:::plain
    clashStatic{{"NON POSSONO VALERE TUTTE<br/>KC1_static_state"}}:::clash
    everyOrder --- clashStatic
    staticCase --- clashStatic
  end
  classDef plain fill:#ffffff,stroke:#222222,color:#111111
  classDef disputed fill:#ffffff,stroke:#222222,stroke-width:3px,color:#111111
  classDef added fill:#ececea,stroke:#4a4a4a,stroke-dasharray: 5 5,color:#4a4a4a
  classDef clash fill:#f6e2e2,stroke:#8a1c1c,stroke-width:2px,color:#8a1c1c
```

- <a id="point-2"></a>**Punto 2, La frase di Mises sul calcolo, letta senza il limite che egli le pone, e lo stato statico**: Lean ha dimostrato, in `KC1_static_state` (A0160), che le 2 affermazioni unite al riquadro a sei lati non possono valere tutte.

Un teorema che non compare in alcun punto ha solo la sua scheda: qui nessun teorema lo mette a confronto con gli altri.
Non è segno né di accordo né di confutazione.

Come si legge:

- **Bordo spesso**: una premessa sostenuta da una parte e che appartiene a uno scontro. **Bordo tratteggiato**: una
  premessa che non sta in nessuno dei testi, AGGIUNTA DA NOI PER CONFRONTARLI. **Riquadro a sei lati**: uno scontro,
  dimostrato da Lean.
- **Riquadro arrotondato**: una conclusione. Una freccia dice che la conclusione segue insieme alle altre premesse di quel
  teorema. Non dice che la conclusione vale.
- **RICOSTRUITA**: non è scritta nel testo, l'abbiamo aggiunta noi per rendere esplicito il passaggio.
- Un nome che le due parti usano dentro lo stesso teorema è letto come una cosa sola. Anche questo lo dichiariamo noi;
  questa pagina non elenca ancora quei nomi.
- **Bordo sottile**: una premessa che tutte le parti di quel punto sostengono, o che non è attribuita a nessuno, o che sta
  solo in punti dove non si separano due parti.
- **Un codice fra parentesi**, F e quattro cifre: un testo che il commento della premessa nomina. Un commento può nominare un
  testo anche per dire che cosa non contiene.

I testi che le premesse nominano: **F0195** Mises 1920, Economic Calculation in the Socialist Commonwealth (in Hayek, ed., Collectivist Economic Planning, 1935; archive.org); **F0196** Hayek 1945, The Use of Knowledge in Society, American Economic Review 35 (https://www.econlib.org/library/Essays/hykKnw.html); **F0197** Lange 1938, On the Economic Theory of Socialism (in Lippincott, ed.; archive.org); **F0198** Taylor 1929, The Guidance of Production in a Socialist State (in Lippincott, ed., 1938; archive.org).

## Una premessa messa da parte

Mettere da parte una premessa non dice che è falsa, e una conclusione lasciata aperta non è confutata. Quali premesse
siano vere non si decide qui.

Ogni riga mette da parte una premessa, in ogni teorema in cui compare, e lascia ammesse le altre. RESTA APERTA vuol dire che, con ciò che è ancora ammesso, la conclusione può valere oppure no.

| messa da parte | conclusioni | scontro | che cosa c'è dietro |
|---|---|---|---|
| una alla volta:<br/>In un ordinamento socialista i mezzi di produzione non sono proprietà privata. (`socialism`)<br/>I beni di produzione si scambiano solo dove i mezzi di produzione sono proprietà privata. (`ownership`)<br/>Dove non c'è un libero mercato, per noi quello dei beni di produzione, non c'è un meccanismo dei prezzi. (`noMarket`)<br/>Dove i dati cambiano, senza calcolo economico non c'è un'economia razionale. (`noEconomy`) | Nessun ordinamento socialista può calcolare né, dove i dati cambiano, avere un'economia razionale. **RESTA APERTA** | nessuno | `KC1_no_calculation`: NEEDED: modello trovato dalla ricerca |
| Senza un meccanismo dei prezzi non c'è calcolo economico. (`noPricing`) | Nessun ordinamento socialista può calcolare né, dove i dati cambiano, avere un'economia razionale. **RESTA APERTA** | nessuno | `KC1_no_calculation`: NEEDED: modello trovato dalla ricerca; modello scritto a mano: `KC1_without_pricing_link_countermodel` |
| Il calcolo ha bisogno di un indice delle condizioni a cui le alternative sono offerte. (`needsIndex`) | La conclusione di Mises, con prezzo in senso ampio: nessun ordinamento socialista può calcolare. **RESTA APERTA** | nessuno | `KC3_only_market_index`: NEEDED: modello trovato dalla ricerca |
| Un indice delle alternative esiste solo dove ci sono prezzi di mercato. Lange lo respinge. (`onlyMarket`) | La conclusione di Mises, con prezzo in senso ampio: nessun ordinamento socialista può calcolare. **RESTA APERTA** | nessuno | `KC3_only_market_index`: NEEDED: modello trovato dalla ricerca; modello scritto a mano: `KC3_wide_price_countermodel` |
| Un ordinamento socialista non ha prezzi di mercato per i beni capitali. (`noMarketPrice`) | La conclusione di Mises, con prezzo in senso ampio: nessun ordinamento socialista può calcolare. **RESTA APERTA** | [punto 1](#point-1): le altre POSSONO VALERE INSIEME | `KC3_only_market_index`: NEEDED: modello trovato dalla ricerca<br/>`KC3_both_sides`: NEEDED: modello trovato dalla ricerca |
| una alla volta:<br/>Date le preferenze, le condizioni delle alternative e le risorse, il problema della scelta è risolubile. (`threeData`)<br/>Date preferenze, risorse e funzioni di produzione, sono date le condizioni delle alternative: in parte è nostro. (`termsFromRest`)<br/>Preferenze e risorse sono date in un'economia socialista almeno quanto in una capitalistica. (`sameData`)<br/>In un'economia capitalistica preferenze, risorse e funzioni di produzione sono date. Lange non lo afferma. (`capitalistCase`) | In un'economia socialista il problema della scelta è risolubile, se in una capitalistica si dispone dei dati. **RESTA APERTA** | nessuno | `KC3_soluble_as_in_capitalism`: NEEDED: modello trovato dalla ricerca |
| Gli amministratori socialisti conoscono, o ignorano, le funzioni di produzione quanto gli imprenditori capitalisti. (`sameTechnique`) | In un'economia socialista il problema della scelta è risolubile, se in una capitalistica si dispone dei dati. **RESTA APERTA** | nessuno | `KC3_soluble_as_in_capitalism`: NEEDED: modello trovato dalla ricerca; modello scritto a mano: `KC3_without_technique_countermodel` |
| una alla volta:<br/>Senza prezzi di mercato non c'è calcolo. (`noPricing`)<br/>Un ordinamento socialista ha un indice delle alternative. (`indexGiven`)<br/>L'ordinamento di cui si parla è socialista. (`socialist`) | nessuna conclusione la usa: ognuna **SEGUE** ancora dalle sue premesse | [punto 1](#point-1): le altre POSSONO VALERE INSIEME | `KC3_both_sides`: NEEDED: modello trovato dalla ricerca |
| Dove l'indice è dato c'è calcolo, se sono date anche le preferenze e le risorse. (`indexEnough`) | nessuna conclusione la usa: ognuna **SEGUE** ancora dalle sue premesse | [punto 1](#point-1): le altre POSSONO VALERE INSIEME | `KC3_both_sides`: NEEDED: modello trovato dalla ricerca; modello scritto a mano: `KC3_one_left_out_models` |
| In ogni ordinamento, anche statico, senza calcolo non c'è economia. Mises esclude questa lettura. (`everyOrder`) | nessuna conclusione la usa: ognuna **SEGUE** ancora dalle sue premesse | [punto 2](#point-2): le altre POSSONO VALERE INSIEME | `KC1_static_state`: NEEDED: modello trovato dalla ricerca; modello scritto a mano: `KC1_static_state_models` |
| Un ordinamento socialista statico, razionale senza calcolare, è concepibile, benché impossibile nella realtà. (`staticCase`) | nessuna conclusione la usa: ognuna **SEGUE** ancora dalle sue premesse | [punto 2](#point-2): le altre POSSONO VALERE INSIEME | `KC1_static_state`: NEEDED: modello trovato dalla ricerca |
| Per ogni mente c'è un fatto rilevante che non le può essere dato. (`dispersed`) | Nessuna singola mente può ricavare dai fatti l'uso migliore delle risorse. **RESTA APERTA** Se per fissare i prezzi di equilibrio serve ogni fatto rilevante, nessun ufficio può arrivare a fissarli. **RESTA APERTA** | nessuno | `KC2_no_single_mind`: NEEDED: modello trovato dalla ricerca; modello scritto a mano: `KC2_apart_from_mises_models`<br/>`KC2_no_board_with_holding`: NEEDED: modello trovato dalla ricerca |
| Una mente può ricavare la risposta dai fatti solo se le possono essere dati tutti i fatti rilevanti. (`onlyIfAll`) | Nessuna singola mente può ricavare dai fatti l'uso migliore delle risorse. **RESTA APERTA** | nessuno | `KC2_no_single_mind`: NEEDED: modello trovato dalla ricerca |
| Chi può fissare i prezzi che pareggiano domanda e offerta può ricevere ogni fatto rilevante. Hayek non lo afferma. (`settingNeedsAll`) | Se per fissare i prezzi di equilibrio serve ogni fatto rilevante, nessun ufficio può arrivare a fissarli. **RESTA APERTA** | nessuno | `KC2_no_board_with_holding`: NEEDED: modello trovato dalla ricerca; modello scritto a mano: `KC2_board_countermodel` |
| una alla volta:<br/>Una valutazione sopra quella giusta lascia un'eccedenza del fattore. (`tooHigh`)<br/>Il caso considerato: alla fine del periodo non c'è né eccedenza né carenza. (`neither`) | Quando non compare né eccedenza né carenza, la valutazione è quella giusta. **RESTA APERTA** | nessuno | `KC4_stop_at_the_right_value`: NEEDED: modello trovato dalla ricerca |
| Una valutazione sotto quella giusta lascia una carenza del fattore. (`tooLow`) | Quando non compare né eccedenza né carenza, la valutazione è quella giusta. **RESTA APERTA** | nessuno | `KC4_stop_at_the_right_value`: NEEDED: modello trovato dalla ricerca; modello scritto a mano: `KC4_no_sign_countermodel` |
| una alla volta:<br/>A ogni tentativo, una valutazione sopra quella giusta lascia un'eccedenza. (`tooHigh`)<br/>A ogni tentativo, una valutazione sotto quella giusta lascia una carenza. (`tooLow`)<br/>Dopo un'eccedenza la valutazione è abbassata, e che il passo sia di un'unità lo diciamo noi. (`lower`)<br/>Dopo una carenza la valutazione è alzata, e che il passo sia di un'unità lo diciamo noi. (`raise`) | Se la valutazione giusta resta dov'è, qualche tentativo la raggiunge. **NON STUDIATO** | nessuno | `KC4_trials_arrive`: la ricerca non ha dato risposta (OUT OF REACH) |
| La valutazione giusta resta la stessa durante i tentativi. Né Taylor né Lange lo affermano. (`still`) | Se la valutazione giusta resta dov'è, qualche tentativo la raggiunge. **RESTA APERTA** | nessuno | `KC4_trials_arrive`: modello scritto a mano: `KC4_moving_target_countermodel` |

## Contate come una sola premessa (dichiarato da noi)

Un riquadro che sta in più di un teorema è lì perché abbiamo dichiarato che la premessa è la stessa. Di ogni
coppia Lean ha verificato solo la forma: un enunciato diventa l'altro rinominando le sue variabili una a una, e la
tabella dà i nomi. Che i due significhino la stessa cosa lo dichiariamo noi, e Lean non lo ha verificato. Una premessa
che è un solo nome ha la forma di qualsiasi altro nome, quindi lì la verifica non dice nulla. I commenti dei due file
Lean, in inglese, stanno fianco a fianco, così che chi legge possa giudicare.

| premessa | in un teorema | in un altro | forma, verificata da Lean |
|---|---|---|---|
| Un ordinamento socialista non ha prezzi di mercato per i beni capitali. | `KC3_only_market_index`, `noMarketPrice`: a socialist order has no prices of capital goods "in the sense of exchange ratios on a market" (page 61, F0197); Mises holds it too (page 112, F0195) | `KC3_both_sides`, `noMarketPrice`: as in KC3_only_market_index (Lange 1938, page 61, F0197); Mises holds it too (page 112, F0195) | STESSA FORMA, con gli stessi nomi |
| Per ogni mente c'è un fatto rilevante che non le può essere dato. | `KC2_no_single_mind`, `dispersed`: for every mind there is a relevant fact that cannot be given to it (Hayek 1945, section I, F0196: the data "are never for the whole society" given "to a single mind which could work out the implications and can never be so given") | `KC2_no_board_with_holding`, `dispersed`: as in KC2_no_single_mind (Hayek 1945, section I, F0196) | STESSA FORMA, con gli stessi nomi |

## I teoremi, uno per uno

Ogni scheda dà le premesse di un teorema e ciò che accade quando una di esse è messa da parte. NEEDED (serve): Lean ha
verificato un modello in cui le altre premesse valgono e la conclusione no. IDLE (inattiva): Lean ha verificato una
dimostrazione che ne fa a meno. NON STUDIATO: la ricerca non ha dato risposta, e questo non dice nulla sulla premessa.
Un modello scritto a mano è un teorema verificato da Lean; che parli di quella premessa è letto dal controllo negativo
che lo nomina, e questo Lean non lo ha verificato.

L'editor nel browser usa la versione stabile corrente di Lean, non sempre quella di questo repository. Il controllo di
riferimento è `verify.sh`.

### A0160 `KC1_no_calculation`

Conclusione: Nessun ordinamento socialista può calcolare né, dove i dati cambiano, avere un'economia razionale. La parola di Lean per il passaggio è VALID: segue dalle premesse della scheda. Questo non dice che valga.

<details><summary>mostra la scheda</summary>

```mermaid
flowchart LR
  commonOwnership["Mises 1920, DEFINIZIONE (F0195)<br/>In un ordinamento socialista i mezzi di produzione non sono proprietà privata.<br/>(socialism)"]:::plain
  exchangeNeedsOwners["Mises 1920, AFFERMATA NEL TESTO (F0195)<br/>I beni di produzione si scambiano solo dove i mezzi di produzione sono proprietà privata.<br/>(ownership)"]:::plain
  noMarketNoPricing["Mises 1920, AFFERMATA NEL TESTO, in parte RICOSTRUITA (F0195)<br/>Dove non c'è un libero mercato, per noi quello dei beni di produzione, non c'è un meccanismo dei prezzi.<br/>(noMarket)"]:::plain
  noPricingNoCalc["Mises 1920, AFFERMATA NEL TESTO (F0195)<br/>Senza un meccanismo dei prezzi non c'è calcolo economico.<br/>(noPricing)"]:::plain
  noCalcNoEconomy["Mises 1920, AFFERMATA NEL TESTO (F0195)<br/>Dove i dati cambiano, senza calcolo economico non c'è un'economia razionale.<br/>(noEconomy)"]:::plain
  noCalculation(["Dalle premesse di Mises 1920:<br/>Nessun ordinamento socialista può calcolare né, dove i dati cambiano, avere un'economia razionale."]):::plain
  commonOwnership -->|"NEEDED"| noCalculation
  exchangeNeedsOwners -->|"NEEDED"| noCalculation
  noMarketNoPricing -->|"NEEDED"| noCalculation
  noPricingNoCalc -->|"NEEDED"| noCalculation
  noCalcNoEconomy -->|"NEEDED"| noCalculation
  classDef plain fill:#ffffff,stroke:#222222,color:#111111
  classDef disputed fill:#ffffff,stroke:#222222,stroke-width:3px,color:#111111
  classDef added fill:#ececea,stroke:#4a4a4a,stroke-dasharray: 5 5,color:#4a4a4a
  classDef clash fill:#f6e2e2,stroke:#8a1c1c,stroke-width:2px,color:#8a1c1c
```

Mettere da parte una premessa non dice che è falsa, e una conclusione lasciata aperta non è confutata. Quali premesse
siano vere non si decide qui.

| messa da parte | risultato | che cosa c'è dietro | anche in |
|---|---|---|---|
| In un ordinamento socialista i mezzi di produzione non sono proprietà privata. (`socialism`) | RESTA APERTA | NEEDED: modello trovato dalla ricerca | - |
| I beni di produzione si scambiano solo dove i mezzi di produzione sono proprietà privata. (`ownership`) | RESTA APERTA | NEEDED: modello trovato dalla ricerca | - |
| Dove non c'è un libero mercato, per noi quello dei beni di produzione, non c'è un meccanismo dei prezzi. (`noMarket`) | RESTA APERTA | NEEDED: modello trovato dalla ricerca | - |
| Senza un meccanismo dei prezzi non c'è calcolo economico. (`noPricing`) | RESTA APERTA | NEEDED: modello trovato dalla ricerca; modello scritto a mano: `KC1_without_pricing_link_countermodel` | - |
| Dove i dati cambiano, senza calcolo economico non c'è un'economia razionale. (`noEconomy`) | RESTA APERTA | NEEDED: modello trovato dalla ricerca | - |

Messa da parte insieme ad altre qualsiasi, una premessa con risposta RESTA APERTA dà ancora RESTA APERTA: meno premesse non danno mai di più.
Dei 32 modi di ammettere o mettere da parte queste premesse, 32 hanno una risposta e 0 sono NON STUDIATI.
Condizioni che stanno dentro la conclusione, senza nome: 1. Sono parte di ciò che dice, quindi non si possono mettere da parte.

[Apri la dimostrazione nel browser](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/snippets/A0160.lean) - [apri il suo controllo negativo](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/controls/A0160_control.lean): lo stesso enunciato con una premessa tolta o indebolita, che deve fallire.

</details>

### A0162 `KC3_only_market_index`

Conclusione: La conclusione di Mises, con prezzo in senso ampio: nessun ordinamento socialista può calcolare. La parola di Lean per il passaggio è VALID: segue dalle premesse della scheda. Questo non dice che valga.

<details><summary>mostra la scheda</summary>

```mermaid
flowchart LR
  calcNeedsIndex["Lange 1938, AFFERMATA NEL TESTO (F0197)<br/>Il calcolo ha bisogno di un indice delle condizioni a cui le alternative sono offerte.<br/>(needsIndex)"]:::plain
  onlyMarketIndex["Mises 1920, come riportato in Lange 1938 (F0197, F0195)<br/>Un indice delle alternative esiste solo dove ci sono prezzi di mercato. Lange lo respinge.<br/>(onlyMarket)"]:::plain
  noMarketPrice["Lange 1938, Mises 1920, AFFERMATA NEL TESTO (F0197, F0195)<br/>Un ordinamento socialista non ha prezzi di mercato per i beni capitali.<br/>(noMarketPrice)"]:::plain
  noCalculationWide(["Dalle premesse di Lange 1938, Mises 1920:<br/>La conclusione di Mises, con prezzo in senso ampio: nessun ordinamento socialista può calcolare."]):::plain
  calcNeedsIndex -->|"NEEDED"| noCalculationWide
  onlyMarketIndex -->|"NEEDED"| noCalculationWide
  noMarketPrice -->|"NEEDED"| noCalculationWide
  classDef plain fill:#ffffff,stroke:#222222,color:#111111
  classDef disputed fill:#ffffff,stroke:#222222,stroke-width:3px,color:#111111
  classDef added fill:#ececea,stroke:#4a4a4a,stroke-dasharray: 5 5,color:#4a4a4a
  classDef clash fill:#f6e2e2,stroke:#8a1c1c,stroke-width:2px,color:#8a1c1c
```

Mettere da parte una premessa non dice che è falsa, e una conclusione lasciata aperta non è confutata. Quali premesse
siano vere non si decide qui.

| messa da parte | risultato | che cosa c'è dietro | anche in |
|---|---|---|---|
| Il calcolo ha bisogno di un indice delle condizioni a cui le alternative sono offerte. (`needsIndex`) | RESTA APERTA | NEEDED: modello trovato dalla ricerca | - |
| Un indice delle alternative esiste solo dove ci sono prezzi di mercato. Lange lo respinge. (`onlyMarket`) | RESTA APERTA | NEEDED: modello trovato dalla ricerca; modello scritto a mano: `KC3_wide_price_countermodel` | - |
| Un ordinamento socialista non ha prezzi di mercato per i beni capitali. (`noMarketPrice`) | RESTA APERTA | NEEDED: modello trovato dalla ricerca | [punto 1](#point-1) |

Messa da parte insieme ad altre qualsiasi, una premessa con risposta RESTA APERTA dà ancora RESTA APERTA: meno premesse non danno mai di più.
Degli 8 modi di ammettere o mettere da parte queste premesse, 8 hanno una risposta e 0 sono NON STUDIATI.
Condizioni che stanno dentro la conclusione, senza nome: 1. Sono parte di ciò che dice, quindi non si possono mettere da parte.

[Apri la dimostrazione nel browser](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/snippets/A0162.lean) - [apri il suo controllo negativo](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/controls/A0162_control.lean): lo stesso enunciato con una premessa tolta o indebolita, che deve fallire.

</details>

### A0162 `KC3_soluble_as_in_capitalism`

Conclusione: In un'economia socialista il problema della scelta è risolubile, se in una capitalistica si dispone dei dati. La parola di Lean per il passaggio è VALID: segue dalle premesse della scheda. Questo non dice che valga.

<details><summary>mostra la scheda</summary>

```mermaid
flowchart LR
  threeData["Lange 1938, AFFERMATA NEL TESTO (F0197)<br/>Date le preferenze, le condizioni delle alternative e le risorse, il problema della scelta è risolubile.<br/>(threeData)"]:::plain
  termsFromRest["Lange 1938, AFFERMATA NEL TESTO, in parte RICOSTRUITA (F0197)<br/>Date preferenze, risorse e funzioni di produzione, sono date le condizioni delle alternative: in parte è nostro.<br/>(termsFromRest)"]:::plain
  sameData["Lange 1938, AFFERMATA NEL TESTO (F0197)<br/>Preferenze e risorse sono date in un'economia socialista almeno quanto in una capitalistica.<br/>(sameData)"]:::plain
  sameTechnique["Lange 1938, AFFERMATA NEL TESTO (F0197)<br/>Gli amministratori socialisti conoscono, o ignorano, le funzioni di produzione quanto gli imprenditori capitalisti.<br/>(sameTechnique)"]:::plain
  capitalistCase["Lange 1938, RICOSTRUITA (F0197)<br/>In un'economia capitalistica preferenze, risorse e funzioni di produzione sono date. Lange non lo afferma.<br/>(capitalistCase)"]:::plain
  solubleSocialist(["Dalle premesse di Lange 1938:<br/>In un'economia socialista il problema della scelta è risolubile, se in una capitalistica si dispone dei dati."]):::plain
  threeData -->|"NEEDED"| solubleSocialist
  termsFromRest -->|"NEEDED"| solubleSocialist
  sameData -->|"NEEDED"| solubleSocialist
  sameTechnique -->|"NEEDED"| solubleSocialist
  capitalistCase -->|"NEEDED"| solubleSocialist
  classDef plain fill:#ffffff,stroke:#222222,color:#111111
  classDef disputed fill:#ffffff,stroke:#222222,stroke-width:3px,color:#111111
  classDef added fill:#ececea,stroke:#4a4a4a,stroke-dasharray: 5 5,color:#4a4a4a
  classDef clash fill:#f6e2e2,stroke:#8a1c1c,stroke-width:2px,color:#8a1c1c
```

Mettere da parte una premessa non dice che è falsa, e una conclusione lasciata aperta non è confutata. Quali premesse
siano vere non si decide qui.

| messa da parte | risultato | che cosa c'è dietro | anche in |
|---|---|---|---|
| Date le preferenze, le condizioni delle alternative e le risorse, il problema della scelta è risolubile. (`threeData`) | RESTA APERTA | NEEDED: modello trovato dalla ricerca | - |
| Date preferenze, risorse e funzioni di produzione, sono date le condizioni delle alternative: in parte è nostro. (`termsFromRest`) | RESTA APERTA | NEEDED: modello trovato dalla ricerca | - |
| Preferenze e risorse sono date in un'economia socialista almeno quanto in una capitalistica. (`sameData`) | RESTA APERTA | NEEDED: modello trovato dalla ricerca | - |
| Gli amministratori socialisti conoscono, o ignorano, le funzioni di produzione quanto gli imprenditori capitalisti. (`sameTechnique`) | RESTA APERTA | NEEDED: modello trovato dalla ricerca; modello scritto a mano: `KC3_without_technique_countermodel` | - |
| In un'economia capitalistica preferenze, risorse e funzioni di produzione sono date. Lange non lo afferma. (`capitalistCase`) | RESTA APERTA | NEEDED: modello trovato dalla ricerca | - |

Messa da parte insieme ad altre qualsiasi, una premessa con risposta RESTA APERTA dà ancora RESTA APERTA: meno premesse non danno mai di più.
Dei 32 modi di ammettere o mettere da parte queste premesse, 32 hanno una risposta e 0 sono NON STUDIATI.

[Apri la dimostrazione nel browser](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/snippets/A0162.lean) - [apri il suo controllo negativo](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/controls/A0162_control.lean): lo stesso enunciato con una premessa tolta o indebolita, che deve fallire.

</details>

### A0162 `KC3_both_sides`

[punto 1](#point-1): Se il calcolo abbia bisogno di prezzi di mercato o di un indice delle alternative. La parola di Lean è INCONSISTENT: le 5 premesse della scheda NON POSSONO VALERE TUTTE.

<details><summary>mostra la scheda</summary>

```mermaid
flowchart LR
  noMarketPriceNoCalc["Mises 1920, AFFERMATA NEL TESTO (F0195)<br/>Senza prezzi di mercato non c'è calcolo.<br/>(noPricing)"]:::disputed
  noMarketPrice["Lange 1938, Mises 1920, AFFERMATA NEL TESTO (F0197, F0195)<br/>Un ordinamento socialista non ha prezzi di mercato per i beni capitali.<br/>(noMarketPrice)"]:::plain
  indexGiven["Lange 1938, AFFERMATA NEL TESTO (F0197)<br/>Un ordinamento socialista ha un indice delle alternative.<br/>(indexGiven)"]:::disputed
  indexEnough["Lange 1938, RICOSTRUITA (F0197)<br/>Dove l'indice è dato c'è calcolo, se sono date anche le preferenze e le risorse.<br/>(indexEnough)"]:::disputed
  orderSocialist["DEFINIZIONE<br/>L'ordinamento di cui si parla è socialista.<br/>(socialist)"]:::plain
  clashIndex{{"NON POSSONO VALERE TUTTE<br/>KC3_both_sides"}}:::clash
  noMarketPriceNoCalc ---|"NEEDED"| clashIndex
  noMarketPrice ---|"NEEDED"| clashIndex
  indexGiven ---|"NEEDED"| clashIndex
  indexEnough ---|"NEEDED"| clashIndex
  orderSocialist ---|"NEEDED"| clashIndex
  classDef plain fill:#ffffff,stroke:#222222,color:#111111
  classDef disputed fill:#ffffff,stroke:#222222,stroke-width:3px,color:#111111
  classDef added fill:#ececea,stroke:#4a4a4a,stroke-dasharray: 5 5,color:#4a4a4a
  classDef clash fill:#f6e2e2,stroke:#8a1c1c,stroke-width:2px,color:#8a1c1c
```

Mettere da parte una premessa non dice che è falsa, e una conclusione lasciata aperta non è confutata. Quali premesse
siano vere non si decide qui.

| messa da parte | risultato | che cosa c'è dietro | anche in |
|---|---|---|---|
| Senza prezzi di mercato non c'è calcolo. (`noPricing`) | POSSONO VALERE INSIEME | NEEDED: modello trovato dalla ricerca | - |
| Un ordinamento socialista non ha prezzi di mercato per i beni capitali. (`noMarketPrice`) | POSSONO VALERE INSIEME | NEEDED: modello trovato dalla ricerca | - |
| Un ordinamento socialista ha un indice delle alternative. (`indexGiven`) | POSSONO VALERE INSIEME | NEEDED: modello trovato dalla ricerca | - |
| Dove l'indice è dato c'è calcolo, se sono date anche le preferenze e le risorse. (`indexEnough`) | POSSONO VALERE INSIEME | NEEDED: modello trovato dalla ricerca; modello scritto a mano: `KC3_one_left_out_models` | - |
| L'ordinamento di cui si parla è socialista. (`socialist`) | POSSONO VALERE INSIEME | NEEDED: modello trovato dalla ricerca | - |

Messa da parte insieme ad altre qualsiasi, una premessa con risposta POSSONO VALERE INSIEME dà ancora POSSONO VALERE INSIEME: meno premesse non danno mai di più.
Dei 32 modi di ammettere o mettere da parte queste premesse, 32 hanno una risposta e 0 sono NON STUDIATI.

[Apri la dimostrazione nel browser](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/snippets/A0162.lean) - [apri il suo controllo negativo](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/controls/A0162_control.lean): lo stesso enunciato con una premessa tolta o indebolita, che deve fallire.

</details>

### A0160 `KC1_static_state`

[punto 2](#point-2): La frase di Mises sul calcolo, letta senza il limite che egli le pone, e lo stato statico. La parola di Lean è INCONSISTENT: le 2 premesse della scheda NON POSSONO VALERE TUTTE.

<details><summary>mostra la scheda</summary>

```mermaid
flowchart LR
  everyOrder["UNA LETTURA NOSTRA, RICOSTRUITA (F0195)<br/>In ogni ordinamento, anche statico, senza calcolo non c'è economia. Mises esclude questa lettura.<br/>(everyOrder)"]:::plain
  staticCase["Mises 1920, AFFERMATA NEL TESTO (F0195)<br/>Un ordinamento socialista statico, razionale senza calcolare, è concepibile, benché impossibile nella realtà.<br/>(staticCase)"]:::plain
  clashStatic{{"NON POSSONO VALERE TUTTE<br/>KC1_static_state"}}:::clash
  everyOrder ---|"NEEDED"| clashStatic
  staticCase ---|"NEEDED"| clashStatic
  classDef plain fill:#ffffff,stroke:#222222,color:#111111
  classDef disputed fill:#ffffff,stroke:#222222,stroke-width:3px,color:#111111
  classDef added fill:#ececea,stroke:#4a4a4a,stroke-dasharray: 5 5,color:#4a4a4a
  classDef clash fill:#f6e2e2,stroke:#8a1c1c,stroke-width:2px,color:#8a1c1c
```

Mettere da parte una premessa non dice che è falsa, e una conclusione lasciata aperta non è confutata. Quali premesse
siano vere non si decide qui.

| messa da parte | risultato | che cosa c'è dietro | anche in |
|---|---|---|---|
| In ogni ordinamento, anche statico, senza calcolo non c'è economia. Mises esclude questa lettura. (`everyOrder`) | POSSONO VALERE INSIEME | NEEDED: modello trovato dalla ricerca; modello scritto a mano: `KC1_static_state_models` | - |
| Un ordinamento socialista statico, razionale senza calcolare, è concepibile, benché impossibile nella realtà. (`staticCase`) | POSSONO VALERE INSIEME | NEEDED: modello trovato dalla ricerca | - |

Messa da parte insieme ad altre qualsiasi, una premessa con risposta POSSONO VALERE INSIEME dà ancora POSSONO VALERE INSIEME: meno premesse non danno mai di più.
Dei 4 modi di ammettere o mettere da parte queste premesse, 4 hanno una risposta e 0 sono NON STUDIATI.

[Apri la dimostrazione nel browser](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/snippets/A0160.lean) - [apri il suo controllo negativo](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/controls/A0160_control.lean): lo stesso enunciato con una premessa tolta o indebolita, che deve fallire.

</details>

### A0161 `KC2_no_single_mind`

Conclusione: Nessuna singola mente può ricavare dai fatti l'uso migliore delle risorse. La parola di Lean per il passaggio è VALID: segue dalle premesse della scheda. Questo non dice che valga.

<details><summary>mostra la scheda</summary>

```mermaid
flowchart LR
  dispersed["Hayek 1945, AFFERMATA NEL TESTO (F0196)<br/>Per ogni mente c'è un fatto rilevante che non le può essere dato.<br/>(dispersed)"]:::plain
  onlyIfAll["Hayek 1945, AFFERMATA NEL TESTO (F0196)<br/>Una mente può ricavare la risposta dai fatti solo se le possono essere dati tutti i fatti rilevanti.<br/>(onlyIfAll)"]:::plain
  noSingleMind(["Da premesse sostenute da: Hayek 1945.<br/>Nessuna singola mente può ricavare dai fatti l'uso migliore delle risorse."]):::plain
  dispersed -->|"NEEDED"| noSingleMind
  onlyIfAll -->|"NEEDED"| noSingleMind
  classDef plain fill:#ffffff,stroke:#222222,color:#111111
  classDef disputed fill:#ffffff,stroke:#222222,stroke-width:3px,color:#111111
  classDef added fill:#ececea,stroke:#4a4a4a,stroke-dasharray: 5 5,color:#4a4a4a
  classDef clash fill:#f6e2e2,stroke:#8a1c1c,stroke-width:2px,color:#8a1c1c
```

Mettere da parte una premessa non dice che è falsa, e una conclusione lasciata aperta non è confutata. Quali premesse
siano vere non si decide qui.

| messa da parte | risultato | che cosa c'è dietro | anche in |
|---|---|---|---|
| Per ogni mente c'è un fatto rilevante che non le può essere dato. (`dispersed`) | RESTA APERTA | NEEDED: modello trovato dalla ricerca; modello scritto a mano: `KC2_apart_from_mises_models` | - |
| Una mente può ricavare la risposta dai fatti solo se le possono essere dati tutti i fatti rilevanti. (`onlyIfAll`) | RESTA APERTA | NEEDED: modello trovato dalla ricerca | - |

Messa da parte insieme ad altre qualsiasi, una premessa con risposta RESTA APERTA dà ancora RESTA APERTA: meno premesse non danno mai di più.
Dei 4 modi di ammettere o mettere da parte queste premesse, 4 hanno una risposta e 0 sono NON STUDIATI.

[Apri la dimostrazione nel browser](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/snippets/A0161.lean) - [apri il suo controllo negativo](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/controls/A0161_control.lean): lo stesso enunciato con una premessa tolta o indebolita, che deve fallire.

</details>

### A0161 `KC2_no_board_with_holding`

Conclusione: Se per fissare i prezzi di equilibrio serve ogni fatto rilevante, nessun ufficio può arrivare a fissarli. La parola di Lean per il passaggio è VALID: segue dalle premesse della scheda. Questo non dice che valga.

<details><summary>mostra la scheda</summary>

```mermaid
flowchart LR
  dispersed["Hayek 1945, AFFERMATA NEL TESTO (F0196)<br/>Per ogni mente c'è un fatto rilevante che non le può essere dato.<br/>(dispersed)"]:::plain
  settingNeedsAll["UNA LETTURA NOSTRA, RICOSTRUITA (F0196, F0197)<br/>Chi può fissare i prezzi che pareggiano domanda e offerta può ricevere ogni fatto rilevante. Hayek non lo afferma.<br/>(settingNeedsAll)"]:::plain
  noBoard(["Da premesse sostenute da: Hayek 1945. Con: una premessa nostra.<br/>Se per fissare i prezzi di equilibrio serve ogni fatto rilevante, nessun ufficio può arrivare a fissarli."]):::plain
  dispersed -->|"NEEDED"| noBoard
  settingNeedsAll -->|"NEEDED"| noBoard
  classDef plain fill:#ffffff,stroke:#222222,color:#111111
  classDef disputed fill:#ffffff,stroke:#222222,stroke-width:3px,color:#111111
  classDef added fill:#ececea,stroke:#4a4a4a,stroke-dasharray: 5 5,color:#4a4a4a
  classDef clash fill:#f6e2e2,stroke:#8a1c1c,stroke-width:2px,color:#8a1c1c
```

Mettere da parte una premessa non dice che è falsa, e una conclusione lasciata aperta non è confutata. Quali premesse
siano vere non si decide qui.

| messa da parte | risultato | che cosa c'è dietro | anche in |
|---|---|---|---|
| Per ogni mente c'è un fatto rilevante che non le può essere dato. (`dispersed`) | RESTA APERTA | NEEDED: modello trovato dalla ricerca | - |
| Chi può fissare i prezzi che pareggiano domanda e offerta può ricevere ogni fatto rilevante. Hayek non lo afferma. (`settingNeedsAll`) | RESTA APERTA | NEEDED: modello trovato dalla ricerca; modello scritto a mano: `KC2_board_countermodel` | - |

Messa da parte insieme ad altre qualsiasi, una premessa con risposta RESTA APERTA dà ancora RESTA APERTA: meno premesse non danno mai di più.
Dei 4 modi di ammettere o mettere da parte queste premesse, 4 hanno una risposta e 0 sono NON STUDIATI.

[Apri la dimostrazione nel browser](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/snippets/A0161.lean) - [apri il suo controllo negativo](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/controls/A0161_control.lean): lo stesso enunciato con una premessa tolta o indebolita, che deve fallire.

</details>

### A0163 `KC4_stop_at_the_right_value`

Conclusione: Quando non compare né eccedenza né carenza, la valutazione è quella giusta. La parola di Lean per il passaggio è VALID: segue dalle premesse della scheda. Questo non dice che valga.

<details><summary>mostra la scheda</summary>

```mermaid
flowchart LR
  highSurplus["Taylor 1929, AFFERMATA NEL TESTO (F0198)<br/>Una valutazione sopra quella giusta lascia un'eccedenza del fattore.<br/>(tooHigh)"]:::plain
  lowDeficit["Taylor 1929, AFFERMATA NEL TESTO (F0198)<br/>Una valutazione sotto quella giusta lascia una carenza del fattore.<br/>(tooLow)"]:::plain
  noSign["Taylor 1929, DATA PER FATTO, non verificata (F0198)<br/>Il caso considerato: alla fine del periodo non c'è né eccedenza né carenza.<br/>(neither)"]:::plain
  rightValue(["Dalle premesse di Taylor 1929:<br/>Quando non compare né eccedenza né carenza, la valutazione è quella giusta."]):::plain
  highSurplus -->|"NEEDED"| rightValue
  lowDeficit -->|"NEEDED"| rightValue
  noSign -->|"NEEDED"| rightValue
  classDef plain fill:#ffffff,stroke:#222222,color:#111111
  classDef disputed fill:#ffffff,stroke:#222222,stroke-width:3px,color:#111111
  classDef added fill:#ececea,stroke:#4a4a4a,stroke-dasharray: 5 5,color:#4a4a4a
  classDef clash fill:#f6e2e2,stroke:#8a1c1c,stroke-width:2px,color:#8a1c1c
```

Mettere da parte una premessa non dice che è falsa, e una conclusione lasciata aperta non è confutata. Quali premesse
siano vere non si decide qui.

| messa da parte | risultato | che cosa c'è dietro | anche in |
|---|---|---|---|
| Una valutazione sopra quella giusta lascia un'eccedenza del fattore. (`tooHigh`) | RESTA APERTA | NEEDED: modello trovato dalla ricerca | - |
| Una valutazione sotto quella giusta lascia una carenza del fattore. (`tooLow`) | RESTA APERTA | NEEDED: modello trovato dalla ricerca; modello scritto a mano: `KC4_no_sign_countermodel` | - |
| Il caso considerato: alla fine del periodo non c'è né eccedenza né carenza. (`neither`) | RESTA APERTA | NEEDED: modello trovato dalla ricerca | - |

Messa da parte insieme ad altre qualsiasi, una premessa con risposta RESTA APERTA dà ancora RESTA APERTA: meno premesse non danno mai di più.
Degli 8 modi di ammettere o mettere da parte queste premesse, 8 hanno una risposta e 0 sono NON STUDIATI.

[Apri la dimostrazione nel browser](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/snippets/A0163.lean) - [apri il suo controllo negativo](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/controls/A0163_control.lean): lo stesso enunciato con una premessa tolta o indebolita, che deve fallire.

</details>

### A0163 `KC4_trials_arrive`

Conclusione: Se la valutazione giusta resta dov'è, qualche tentativo la raggiunge. La parola di Lean per il passaggio è VALID: segue dalle premesse della scheda. Questo non dice che valga.

<details><summary>mostra la scheda</summary>

```mermaid
flowchart LR
  highSurplusEach["Taylor 1929, AFFERMATA NEL TESTO (F0198)<br/>A ogni tentativo, una valutazione sopra quella giusta lascia un'eccedenza.<br/>(tooHigh)"]:::plain
  lowDeficitEach["Taylor 1929, AFFERMATA NEL TESTO (F0198)<br/>A ogni tentativo, una valutazione sotto quella giusta lascia una carenza.<br/>(tooLow)"]:::plain
  lowerAfter["Taylor 1929, AFFERMATA NEL TESTO, in parte RICOSTRUITA (F0198, F0197)<br/>Dopo un'eccedenza la valutazione è abbassata, e che il passo sia di un'unità lo diciamo noi.<br/>(lower)"]:::plain
  raiseAfter["Taylor 1929, AFFERMATA NEL TESTO, in parte RICOSTRUITA (F0198, F0197)<br/>Dopo una carenza la valutazione è alzata, e che il passo sia di un'unità lo diciamo noi.<br/>(raise)"]:::plain
  still["UNA LETTURA NOSTRA, RICOSTRUITA (F0198, F0197)<br/>La valutazione giusta resta la stessa durante i tentativi. Né Taylor né Lange lo affermano.<br/>(still)"]:::plain
  someTrial(["Da premesse sostenute da: Taylor 1929. Con: una premessa nostra.<br/>Se la valutazione giusta resta dov'è, qualche tentativo la raggiunge."]):::plain
  highSurplusEach -->|"NON STUDIATO"| someTrial
  lowDeficitEach -->|"NON STUDIATO"| someTrial
  lowerAfter -->|"NON STUDIATO"| someTrial
  raiseAfter -->|"NON STUDIATO"| someTrial
  still -->|"modello scritto a mano: KC4_moving_target_countermodel"| someTrial
  classDef plain fill:#ffffff,stroke:#222222,color:#111111
  classDef disputed fill:#ffffff,stroke:#222222,stroke-width:3px,color:#111111
  classDef added fill:#ececea,stroke:#4a4a4a,stroke-dasharray: 5 5,color:#4a4a4a
  classDef clash fill:#f6e2e2,stroke:#8a1c1c,stroke-width:2px,color:#8a1c1c
```

Mettere da parte una premessa non dice che è falsa, e una conclusione lasciata aperta non è confutata. Quali premesse
siano vere non si decide qui.

| messa da parte | risultato | che cosa c'è dietro | anche in |
|---|---|---|---|
| A ogni tentativo, una valutazione sopra quella giusta lascia un'eccedenza. (`tooHigh`) | NON STUDIATO | la ricerca non ha dato risposta (OUT OF REACH) | - |
| A ogni tentativo, una valutazione sotto quella giusta lascia una carenza. (`tooLow`) | NON STUDIATO | la ricerca non ha dato risposta (OUT OF REACH) | - |
| Dopo un'eccedenza la valutazione è abbassata, e che il passo sia di un'unità lo diciamo noi. (`lower`) | NON STUDIATO | la ricerca non ha dato risposta (OUT OF REACH) | - |
| Dopo una carenza la valutazione è alzata, e che il passo sia di un'unità lo diciamo noi. (`raise`) | NON STUDIATO | la ricerca non ha dato risposta (OUT OF REACH) | - |
| La valutazione giusta resta la stessa durante i tentativi. Né Taylor né Lange lo affermano. (`still`) | RESTA APERTA | modello scritto a mano: `KC4_moving_target_countermodel` | - |
| due o più fra `tooHigh`, `tooLow`, `lower`, `raise` | NON STUDIATO | nessuno ha posto la domanda per tutte insieme | - |

Messa da parte insieme ad altre qualsiasi, una premessa con risposta RESTA APERTA dà ancora RESTA APERTA: meno premesse non danno mai di più.
Dei 32 modi di ammettere o mettere da parte queste premesse, 17 hanno una risposta e 15 sono NON STUDIATI.

[Apri la dimostrazione nel browser](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/snippets/A0163.lean) - [apri il suo controllo negativo](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/controls/A0163_control.lean): lo stesso enunciato con una premessa tolta o indebolita, che deve fallire.

</details>

## Che cosa questa mappa non dice

- Quali premesse accettare, e quale parte abbia ragione.
- Che una premessa messa da parte sia negata. Il suo opposto è un'altra premessa, con un suo teorema.
- Se un'altra ricostruzione dei testi metterebbe il disaccordo altrove.
- Nulla su uno stato segnato NON STUDIATO.
- Nessun legame fra due teoremi oltre ai riquadri dichiarati uguali.

In tutto: 9 teoremi, 156 stati, 141 con una risposta, 15 NON STUDIATI.
