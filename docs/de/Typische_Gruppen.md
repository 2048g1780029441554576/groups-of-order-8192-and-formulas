# Wie sieht eine typische Gruppe der Ordnung 2048, 4096 oder 8192 aus?

[English](../en/Typical_groups.md)

Im Oktober 2026 haben Ning Su und Binzhou Xia den Vorabdruck
[*Almost all finite groups are 2-groups of class two*](https://arxiv.org/abs/2610.11092)
veröffentlicht. Er enthält eine Näherung für die Anzahl der Gruppen der Ordnung 2^m, die
im Grenzwert genau wird, und beschreibt, wie eine typische Gruppe für sehr großes m
aussieht. Hier vergleichen wir das mit unseren genauen Zahlen.

## Die Anzahl der Gruppen

| Ordnung | Genaue Anzahl | Anzahl / Näherung | Zwei Schichten |
|---|---:|---:|---:|
| 2^8 = 256 | 56.092 | 2,030 | 53,623 % |
| 2^9 = 512 | 10.494.213 | 1,669 | 83,720 % |
| 2^10 = 1024 | 49.487.367.289 | 0,961 | 98,618 % |
| 2^11 = 2048 | 1.780.029.441.554.576 | 0,938 | 99,677 % |
| 2^12 = 4096 | 1.058.184.632.723.559.329.137 | 1,196 | 99,963 % |
| 2^13 = 8192 | 28.879.247.138.101.957.041.153.318.843 | 0,973 | 99,999 % |

Die Näherung ist M₂(m) aus Satz 1.2 des Vorabdrucks. Beim Wert 1 wären beide gleich. Bei
Ordnung 8192 ist die Näherung rund 3 % zu groß. Bei 4096 ist der Abstand mit rund
20 % noch deutlich größer.

*Zwei Schichten* heißt: Die absteigende Exponent-2-Zentralreihe hat die Länge zwei. In
der Sprache des Vorabdrucks ist die Frattini-Untergruppe zentral und elementarabelsch.
Dort wird bewiesen, dass der Anteil dieser Gruppen gegen 100 % geht.

## Wie viele Erzeuger braucht man?

Die Zahl der Erzeuger ist die kleinste Anzahl von Elementen, aus denen sich die ganze
Gruppe aufbauen lässt.

| Ordnung | Erzeuger | Genauer Anteil | Grenzwert |
|---|---:|---:|---:|
| 1024 | 5 | 1,51 % | 0,0 % |
| 1024 | 6 | 97,01 % | 100,0 % |
| 1024 | 7 | 1,47 % | 0,0 % |
| 2048 | 6 | 11,62 % | 11,1 % |
| 2048 | 7 | 88,36 % | 88,9 % |
| 4096 | 7 | 80,43 % | 100,0 % |
| 4096 | 8 | 19,55 % | 0,0 % |
| 8192 | 7 | 0,39 % | 0,0 % |
| 8192 | 8 | 99,23 % | 100,0 % |
| 8192 | 9 | 0,38 % | 0,0 % |

*Grenzwert* ist die Verteilung aus Satz 1.4 für denselben Rest von m modulo 3. Anteile
unter 0,1 % sind weggelassen. Bei 2048 und 8192 liegen die genauen Anteile schon nahe daran.
Bei 4096 braucht noch fast jede fünfte Gruppe 8 Erzeuger, obwohl dieser Anteil gegen null geht.

## Wie verlässlich ist das?

* Die Zahl für die Ordnung 2048 ist mit allen Teilergebnissen in Lean bewiesen.
* Die Zahlen für 4096 und 8192 sind berechnet, aber **nicht** in Lean bewiesen. Die Zahlen
  bis 1024 sind aus der Literatur bekannt.
* Die Übereinstimmung macht die Zahlen plausibel, beweist sie aber nicht. Kleine Fehler
  würde man so nicht bemerken.
* Die Sätze des Vorabdrucks sagen nichts Bestimmtes über eine einzelne Ordnung wie 2048.
  Sie beschreiben den Grenzwert.

Die Teilergebnisse für 8192 stehen in [`results/8192`](../../results/8192). Addiert man die
Profile mit gleichem ersten Eintrag, erhält man die Tabelle oben. Diese Seite hat ein
KI-System unter menschlicher Anleitung geschrieben.
