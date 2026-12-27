"""All 176 boxes in the checker domain, in thousandths."""
from select_middle_tables import boxes, lower_boxes, upper_boxes

def domain():
    yield from lower_boxes()
    yield from boxes()
    yield from upper_boxes()

if __name__ == '__main__':
    data = list(domain())
    assert len(set((x,b) for x,_,b,_ in data)) == len(data) == 176
    for row in data:
        print(*row)
