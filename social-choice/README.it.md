[English](README.md) | **Italiano**

# Scelta sociale

Stato dell'analisi: profondità 2: 10 righe (criteri soddisfatti singolarmente, su 10 righe: fonte per ogni premessa 10, obiezioni e repliche 0, taratura su un risultato pubblicato 1); revisione: verificata dalla macchina; revisione umana: nessuna per ora; revisione paritaria: nessuna; ampiezza: non ancora misurata.

Un dominio di Tollens (vedi `README.it.md` per il metodo e i tipi di verdetto). I percorsi qui sotto
sono relativi alla radice del repository.

La teoria della scelta sociale si chiede come le preferenze di più votanti possano essere combinate
in un'unica graduatoria sociale. Il paradosso di Condorcet (`classics/README.md`, riga A0030) mostra che
la maggioranza a coppie può produrre un ciclo anche quando ogni votante presenta una graduatoria
coerente. Il teorema di impossibilità di Arrow (Arrow 1950, 1951) generalizza il punto: nessuna
regola soddisfa insieme un breve elenco di condizioni. Questo dominio scrive quell'elenco come
premesse con nome, ne dimostra l'INCONSISTENZA congiunta per una dimensione piccola e fissata (A0100) e
fornisce, per ogni premessa tranne l'asimmetria, una regola concreta che soddisfa tutte le altre
(A0101-A0109): togliendo una qualsiasi di quelle premesse l'insieme che resta è CONSISTENTE. Per
l'asimmetria una regola simile non è data (vedi "L'asimmetria non ha una riga" più sotto).

Lean decide la forma, mai quale premessa abbandonare. Quale condizione una regola di voto debba
cedere è una questione di valore (la voce della Stanford Encyclopedia, Sez. 4, discute ogni
condizione con gli argomenti a favore e contro); la tabella qui sotto mostra quanto costa ciascuna
scelta, con una regola per ogni premessa tolta, tranne l'asimmetria.

## Le premesse

Tutte in `Proofs/SocialChoice/Arrow.lean`, enunciate per qualsiasi tipo di votanti, alternative e
preferenze individuali; ciascuna è una definizione e compare come ipotesi con nome nel teorema che la
usa. La formulazione segue la forma canonica della Stanford Encyclopedia of Philosophy, "Arrow's
Theorem" (Morreau), Sez. 3.1, e Nipkow 2009, Sez. 2.

| nome in Lean | premessa | in parole |
|---|---|---|
| `Unrestricted` | dominio non ristretto | la regola tratta ogni profilo (ogni combinazione di graduatorie individuali) |
| `Complete`, `Asymmetric`, `Transitive` | ordinamento sociale | la relazione sociale è una graduatoria stretta: di due alternative diverse una è preferita, mai entrambe, e la relazione è transitiva |
| `WeakPareto` | Pareto debole (unanimità) | se ogni votante preferisce strettamente x a y, lo fa anche la società |
| `IIA` | indipendenza dalle alternative irrilevanti | la posizione sociale di x rispetto a y dipende solo da come ogni votante pone x rispetto a y |
| `NonDictatorship` | assenza di dittatore | nessun votante la cui ogni preferenza stretta sia sempre quella sociale |
| il tipo `Alt` | almeno tre alternative | A0100 ne usa esattamente tre: a, b, c |

Le preferenze individuali sono graduatorie strette (`Ranking`, i sei ordini stretti di a, b, c),
come nella teoria `Arrow_Order` di Nipkow. La Stanford Encyclopedia enuncia le condizioni per
ordinamenti deboli (pari merito ammessi) da entrambi i lati; graduatorie strette per i votanti
rendono il dominio più piccolo (un'impossibilità su un dominio più piccolo è un enunciato più
forte), e una graduatoria sociale stretta è un requisito più forte (un'impossibilità sotto un
requisito più forte è un enunciato più debole). I verdetti qui sotto valgono solo nel caso stretto.

## Calibrazione: la dimostrazione pubblicata verificata a macchina

Nipkow, "Social Choice Theory in HOL: Arrow and Gibbard-Satterthwaite", Journal of Automated
Reasoning 43 (2009) 289-304, con le teorie Isabelle/HOL nell'Archive of Formal Proofs, voce
`ArrowImpossibilityGS` (https://www.isa-afp.org/entries/ArrowImpossibilityGS.html). Letti per
questa riga: la copia d'autore dell'articolo (https://www.proof.cit.tum.de/~nipkow/pubs/arrow.pdf) e
i file di teoria `Arrow_Order.thy` e `Arrow_Utility.thy` della versione AFP corrente.

- **Che cosa dimostra.** Il Teorema 1 dell'articolo: "Let the set of individuals and alternatives be
  finite and let there be at least 3 alternatives. Then any social welfare function that satisfies
  unanimity and independence of irrelevant alternatives is a dictatorship." È formalizzato due
  volte, seguendo due dimostrazioni di Geanakoplos (2005): in `Arrow_Utility` con preferenze come
  funzioni di utilità (pari merito ammessi, alternative in numero finito), e in `Arrow_Order`
  (teorema `Arrow`) con preferenze come ordini lineari stretti, dove l'articolo osserva "we drop the
  finiteness assumption, which turns out to be unnecessary". In entrambe i votanti sono un insieme
  finito qualsiasi e le alternative sono supposte almeno tre.
- **Che cosa dimostra A0100.** Il caso di `Arrow_Order` a una dimensione fissata: 2 votanti, esattamente
  3 alternative, graduatorie strette per i votanti e per la società, una regola definita su ogni
  profilo, Pareto debole (la "unanimity" dell'articolo) e IIA implicano un dittatore
  (`arrow_dictator`); aggiungendo l'assenza di dittatore si ottiene False (`arrow`).
- **Accordo.** Il verdetto concorda con quello di Nipkow a quella dimensione: A0100 è un caso
  particolare di `Arrow`. Non implica il teorema generale: non dice nulla su 3 o più votanti né su 4
  o più alternative.
- **Differenze.** `dictator F i` di Nipkow dice che l'ordine sociale è uguale a quello del votante i;
  `Dictator` di A0100 dice che ogni preferenza stretta del votante i è sociale. Con un ordine sociale
  lineare stretto le due dicono la stessa cosa (una direzione è il lemma `dictatorI` di Nipkow). La
  dimostrazione non è quella di Geanakoplos: A0100 riduce l'enunciato a un controllo finito. Sotto IIA,
  Pareto debole, completezza e asimmetria, una regola per 2 votanti e 3 alternative è fissata da
  sei bit (su ciascuna delle tre coppie, chi vince quando i votanti sono in disaccordo); `decide` verifica che
  delle 64 tabelle solo le due dittature sono transitive su tutti i 36 profili (`tab_trans_dict`), e
  i lemmi ponte mostrano che ogni regola che soddisfa le premesse è una delle tabelle
  (`rule_eq_tab`). Il metodo non scala: con 3 votanti le tabelle sono 2^18.

## Righe

| id | argomentazione | verdetto (Lean) | premessa che decide | fonte |
|----|----------------|-----------------|---------------------|-------|
| A0100 (era S1) | teorema di Arrow, 2 votanti e 3 alternative (`arrow`, `arrow_dictator`) | INCONSISTENTE: dominio non ristretto, relazione sociale completa, asimmetrica e transitiva, Pareto debole, IIA, assenza di dittatore; VALIDO (forma col dittatore): le prime sei danno un dittatore. Calibrazione: concorda con Nipkow 2009 (`Arrow_Order`, teorema `Arrow`) a questa dimensione | tutte insieme; le righe A0101-A0109 danno, per ogni premessa tranne l'asimmetria, una regola che soddisfa le altre | Nipkow 2009, Teorema 1 e Sez. 5; AFP `ArrowImpossibilityGS`; Arrow 1950, 1951 |
| A0101 (era S2) | senza assenza di dittatore: la dittatura del votante 1 (`s2_dictatorship`) | CONSISTENTE: dominio non ristretto, ordinamento sociale, Pareto debole e IIA valgono tutti; il votante 1 è un dittatore, il votante 2 no | assenza di dittatore | Stanford Encyclopedia, "Arrow's Theorem", Sez. 4.4 |
| A0102 (era S3) | senza Pareto debole: la graduatoria imposta a > b > c (`s3_imposed`) | CONSISTENTE: dominio non ristretto, ordinamento sociale, IIA e assenza di dittatore valgono; Pareto debole fallisce (entrambi i votanti possono porre b sopra a) | Pareto debole | Stanford Encyclopedia, "Arrow's Theorem", Sez. 4.3 |
| A0103 (era S4) | senza IIA: il metodo Borda, 2 votanti, pari merito risolti con l'ordine a, b, c (`s4_borda`, `s4_borda_not_iia`) | CONSISTENTE: dominio non ristretto, ordinamento sociale, Pareto debole e assenza di dittatore valgono; IIA fallisce: i profili (abc, bca) e (acb, bac) coincidono su a rispetto a b per entrambi i votanti, eppure la società pone b sopra a nel primo e a sopra b nel secondo | IIA | Stanford Encyclopedia, "Arrow's Theorem", Sez. 4.5 e 5.2 ("Borda counting, it will be seen, violates I") |
| A0104 (era S5) | senza transitività, 2 votanti: il votante 1 decide la coppia {a, b}, il votante 2 le altre (`s5_split`, `s5_split_not_transitive`) | CONSISTENTE: dominio non ristretto, completezza, asimmetria, Pareto debole, IIA e assenza di dittatore valgono; la transitività fallisce: in (abc, bca) la società pone a sopra b, b sopra c, c sopra a | transitività della relazione sociale | nuovo lavoro formale (una costruzione da manuale, nessuna fonte letta per essa) |
| A0105 (era S6) | senza transitività, 3 votanti: la maggioranza a coppie (`s6_majority`, `s6_condorcet_cycle`) | CONSISTENTE: dominio non ristretto, completezza, asimmetria, Pareto debole, IIA e assenza di dittatore valgono per la maggioranza di tre votanti; la transitività fallisce sul profilo di Condorcet (abc, bca, cab), il profilo della riga A0030 dei classici | transitività della relazione sociale | Condorcet 1785 come nella riga A0030 dei classici; Stanford Encyclopedia, "Arrow's Theorem", Sez. 1 e 3.1 |
| A0106 (era S7) | senza dominio non ristretto, 2 votanti: ogni votante pone a > b > c oppure c > b > a; vince l'accordo, altrimenti a > b > c (`s7_axis_domain`) | CONSISTENTE su quel dominio: ordinamento sociale, Pareto debole, IIA e assenza di dittatore valgono; il dominio non è non ristretto, e la stessa regola su ogni profilo viola Pareto debole | dominio non ristretto | nuovo lavoro formale |
| A0107 (era S8) | senza dominio non ristretto, 3 votanti: graduatorie a picco singolo sull'asse a - b - c, maggioranza a coppie (`s8_single_peaked`) | CONSISTENTE su quel dominio: ordinamento sociale, Pareto debole, IIA e assenza di dittatore valgono; sul dominio non ristretto la maggioranza non è transitiva su ogni profilo: forma un ciclo sul profilo di Condorcet (A0105) | dominio non ristretto | Black 1948, come enunciato nella Stanford Encyclopedia, "Arrow's Theorem", Sez. 5.1 ("if the number of voters is odd, and their preference profile is single peaked, pairwise majority decision always delivers up an ordering") |
| A0108 (era S9) | senza "almeno tre alternative": due alternative p, q, "p, salvo che entrambi i votanti preferiscano q" (`s9_two_alternatives`) | CONSISTENTE: ogni altra premessa vale con due alternative | il numero di alternative | Nipkow 2009, Teorema 1 ("at least 3 alternatives") |
| A0109 (era S10) | senza completezza: la società preferisce x a y solo quando lo fanno entrambi i votanti (`s10_unanimity`) | CONSISTENTE: dominio non ristretto, asimmetria, transitività, Pareto debole, IIA e assenza di dittatore valgono; la completezza fallisce ogni volta che i votanti sono in disaccordo | completezza della relazione sociale | nuovo lavoro formale |

Le regole A0101-A0104, A0106, A0108 e A0109 usano 2 votanti, la dimensione di A0100. A0105 e A0107 usano 3 votanti perché
la maggioranza a coppie richiede un numero dispari di votanti per essere completa; il teorema di
Arrow per 3 votanti è il risultato generale di Nipkow, non ridimostrato qui.

Quale riga toglie quale premessa:

- dominio non ristretto: A0106 (2 votanti), A0107 (3 votanti);
- completezza: A0109;
- asimmetria: nessuna riga (vedi sotto);
- transitività: A0104 (2 votanti), A0105 (3 votanti);
- Pareto debole: A0102;
- IIA: A0103;
- assenza di dittatore: A0101;
- almeno tre alternative: A0108.

**L'asimmetria non ha una riga.** Con le definizioni sopra (ogni preferenza stretta di un dittatore è
sociale), una ricerca su tutte le 2^21 regole per 2 votanti e 3 alternative che soddisfano IIA (uno
script Python eseguito durante la stesura di questa pagina, non una dimostrazione Lean) non ne ha
trovata nessuna che sia completa, transitiva, paretiana in senso debole e senza dittatore senza
essere asimmetrica. A questa dimensione l'asimmetria quindi non sembra indipendente dalle altre
premesse; il punto NON è verificato da Lean.

Ogni riga ha uno snippet autonomo `social-choice/snippets/<id>.lean` e un controllo negativo
`social-choice/controls/<id>_control.lean`. Il controllo di A0100 toglie a turno ogni premessa dal
teorema e la dimostrazione fallisce; ogni controllo dei modelli afferma la premessa che il modello
abbandona (per A0106, A0107 anche la stessa regola su ogni profilo) e `decide` la refuta. `bash verify.sh`
ricontrolla tutto.

## Fonti

- Kenneth Arrow, "A difficulty in the concept of social welfare", Journal of Political Economy 58
  (1950) 328-346; Social Choice and Individual Values, 1951. Citati come in Nipkow 2009 (riferimenti
  1, 2); non letti per questa pagina.
- Tobias Nipkow, "Social Choice Theory in HOL: Arrow and Gibbard-Satterthwaite", Journal of
  Automated Reasoning 43 (2009) 289-304, https://doi.org/10.1007/s10817-009-9147-4; copia d'autore
  https://www.proof.cit.tum.de/~nipkow/pubs/arrow.pdf. Letto.
- Tobias Nipkow, "Arrow and Gibbard-Satterthwaite", Archive of Formal Proofs, 2008,
  https://www.isa-afp.org/entries/ArrowImpossibilityGS.html (teorie `Arrow_Utility`, `Arrow_Order`,
  `GS`). `Arrow_Order` e `Arrow_Utility` letti.
- John Geanakoplos, "Three brief proofs of Arrow's impossibility theorem", Economic Theory 26 (2005)
  211-215. Citato come in Nipkow 2009 (riferimento 5); non letto per questa pagina.
- Michael Morreau, "Arrow's Theorem", Stanford Encyclopedia of Philosophy (prima pubblicazione 2014,
  revisione sostanziale 7 dicembre 2025), https://plato.stanford.edu/entries/arrows-theorem/. Letto
  (Sez. 1, 3.1, 4, 5.1).
- Duncan Black (1948), citato come nella voce della Stanford Encyclopedia sopra; non letto per
  questa pagina.
